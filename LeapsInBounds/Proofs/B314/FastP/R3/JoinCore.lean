module
public import LeapsInBounds.Proofs.B314.FastB.Core
public import LeapsInBounds.Proofs.B314.FastP.R3.S0
public import LeapsInBounds.Proofs.B314.FastP.R3.S1
public import LeapsInBounds.Proofs.B314.FastP.R3.S2
public import LeapsInBounds.Proofs.B314.FastP.R3.S3
public import LeapsInBounds.Proofs.B314.FastP.R3.S4
public import LeapsInBounds.Proofs.B314.FastP.R3.S5
public import LeapsInBounds.Proofs.B314.FastP.R3.S6
public import LeapsInBounds.Proofs.B314.FastP.R3.S7
public import LeapsInBounds.Proofs.B314.FastP.R3.S8
public import LeapsInBounds.Proofs.B314.FastP.R3.S9
public import LeapsInBounds.Proofs.B314.FastP.R3.S10
public import LeapsInBounds.Proofs.B314.FastP.R3.S11
public import LeapsInBounds.Proofs.B314.FastP.R3.S12
public import LeapsInBounds.Proofs.B314.FastP.R3.S13
public import LeapsInBounds.Proofs.B314.FastP.R3.S14
public import LeapsInBounds.Proofs.B314.FastP.R3.S15
public import LeapsInBounds.Proofs.B314.FastP.R3.S16
public import LeapsInBounds.Proofs.B314.FastP.R3.S17
public import LeapsInBounds.Proofs.B314.FastP.R3.S18
public import LeapsInBounds.Proofs.B314.FastP.R3.S19
public import LeapsInBounds.Proofs.B314.FastP.R3.S20
public import LeapsInBounds.Proofs.B314.FastP.R3.S21
public import LeapsInBounds.Proofs.B314.FastP.R3.S22
public import LeapsInBounds.Proofs.B314.FastP.R3.S23
public import LeapsInBounds.Proofs.B314.FastP.R3.S24
public import LeapsInBounds.Proofs.B314.FastP.R3.S25
public import LeapsInBounds.Proofs.B314.FastP.R3.S26
public import LeapsInBounds.Proofs.B314.FastP.R3.S27
public import LeapsInBounds.Proofs.B314.FastP.R3.S28
public import LeapsInBounds.Proofs.B314.FastP.R3.S29
public import LeapsInBounds.Proofs.B314.FastP.R3.S30
public import LeapsInBounds.Proofs.B314.FastP.R3.S31
public import LeapsInBounds.Proofs.B314.FastP.R3.S32
public import LeapsInBounds.Proofs.B314.FastP.R3.S33
public import LeapsInBounds.Proofs.B314.FastP.R3.S34
public import LeapsInBounds.Proofs.B314.FastP.R3.S35
public import LeapsInBounds.Proofs.B314.FastP.R3.S36
public import LeapsInBounds.Proofs.B314.FastP.R3.S37
public import LeapsInBounds.Proofs.B314.FastP.R3.S38
public import LeapsInBounds.Proofs.B314.FastP.R3.S39
public import LeapsInBounds.Proofs.B314.FastP.R3.S40
public import LeapsInBounds.Proofs.B314.FastP.R3.S41
public import LeapsInBounds.Proofs.B314.FastP.R3.S42
public import LeapsInBounds.Proofs.B314.FastP.R3.S43
public import LeapsInBounds.Proofs.B314.FastP.R3.S44
public import LeapsInBounds.Proofs.B314.FastP.R3.S45
public import LeapsInBounds.Proofs.B314.FastP.R3.S46
public import LeapsInBounds.Proofs.B314.FastP.R3.S47
public import LeapsInBounds.Proofs.B314.FastP.R3.S48
public import LeapsInBounds.Proofs.B314.FastP.R3.S49
public import LeapsInBounds.Proofs.B314.FastP.R3.S50
public import LeapsInBounds.Proofs.B314.FastP.R3.S51
public import LeapsInBounds.Proofs.B314.FastP.R3.S52
public import LeapsInBounds.Proofs.B314.FastP.R3.S53
public import LeapsInBounds.Proofs.B314.FastP.R3.S54
public import LeapsInBounds.Proofs.B314.FastP.R3.S55

public section
namespace LeapsInBounds.Proofs.B314.FastP.R3
open CoreEval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem compose (D : List Board → Prop)
    (wideBack : ∀ {n d : Nat} {p q}, wideAdvance 26 n d p = q → D q → D p)
    (chain : ∀ {p q r}, (D q → D p) → (D r → D q) → D r → D p)
    (left : ∀ {p q r t} (j : Nat), (D q → D p) → (D t → D r) →
      q ++ r.drop j = r → D t → D (p ++ r.drop j))
    (right : ∀ {p q r t} (j : Nat), (D q → D p) → (D t → D r) →
      r ++ q.drop j = q → D (t ++ q.drop j) → D p) :
    D [] → D [seed 26] := by
  have h0 := (right 44 (wideBack FastP.R3.c0) (wideBack FastP.R3.c1) rfl)
  have h1 := (right 54 (wideBack FastP.R3.c2) (wideBack FastP.R3.c3) rfl)
  have h2 := (right 48 h0 h1 rfl)
  have h3 := (left 69 (wideBack FastP.R3.c4) (wideBack FastP.R3.c5) rfl)
  have h4 := (right 15 (wideBack FastP.R3.c6) (wideBack FastP.R3.c7) rfl)
  have h5 := (left 0 h3 h4 rfl)
  have h6 := (right 80 h2 h5 rfl)
  have h7 := (right 73 (wideBack FastP.R3.c8) (wideBack FastP.R3.c9) rfl)
  have h8 := (left 87 (wideBack FastP.R3.c10) (wideBack FastP.R3.c11) rfl)
  have h9 := (right 76 h7 h8 rfl)
  have h10 := (right 108 (wideBack FastP.R3.c12) (wideBack FastP.R3.c13) rfl)
  have h11 := (left 0 (wideBack FastP.R3.c15) (wideBack FastP.R3.c16) rfl)
  have h12 := (left 4 (wideBack FastP.R3.c14) h11 rfl)
  have h13 := (left 4 h10 h12 rfl)
  have h14 := (left 130 h9 h13 rfl)
  have h15 := (right 67 h6 h14 rfl)
  have h16 := (left 37 (wideBack FastP.R3.c17) (wideBack FastP.R3.c18) rfl)
  have h17 := (left 0 (wideBack FastP.R3.c19) (wideBack FastP.R3.c20) rfl)
  have h18 := (left 156 h16 h17 rfl)
  have h19 := (right 5 (wideBack FastP.R3.c21) (wideBack FastP.R3.c22) rfl)
  have h20 := (left 11 (wideBack FastP.R3.c23) (wideBack FastP.R3.c24) rfl)
  have h21 := (left 53 h19 h20 rfl)
  have h22 := (left 0 h18 h21 rfl)
  have h23 := (right 112 (wideBack FastP.R3.c25) (wideBack FastP.R3.c26) rfl)
  have h24 := (left 40 (wideBack FastP.R3.c27) (wideBack FastP.R3.c28) rfl)
  have h25 := (left 19 h23 h24 rfl)
  have h26 := (left 100 (wideBack FastP.R3.c29) (wideBack FastP.R3.c30) rfl)
  have h27 := (left 0 (wideBack FastP.R3.c32) (wideBack FastP.R3.c33) rfl)
  have h28 := (left 88 (wideBack FastP.R3.c31) h27 rfl)
  have h29 := (left 0 h26 h28 rfl)
  have h30 := (left 65 h25 h29 rfl)
  have h31 := (right 79 h22 h30 rfl)
  have h32 := (right 75 h15 h31 rfl)
  have h33 := (left 38 (wideBack FastP.R3.c34) (wideBack FastP.R3.c35) rfl)
  have h34 := (left 40 (wideBack FastP.R3.c36) (wideBack FastP.R3.c37) rfl)
  have h35 := (left 54 h33 h34 rfl)
  have h36 := (right 103 (wideBack FastP.R3.c38) (wideBack FastP.R3.c39) rfl)
  have h37 := (left 0 (wideBack FastP.R3.c40) (wideBack FastP.R3.c41) rfl)
  have h38 := (left 23 h36 h37 rfl)
  have h39 := (left 138 h35 h38 rfl)
  have h40 := (left 0 (wideBack FastP.R3.c42) (wideBack FastP.R3.c43) rfl)
  have h41 := (right 8 (wideBack FastP.R3.c44) (wideBack FastP.R3.c45) rfl)
  have h42 := (right 30 h40 h41 rfl)
  have h43 := (right 121 (wideBack FastP.R3.c46) (wideBack FastP.R3.c47) rfl)
  have h44 := (right 18 (wideBack FastP.R3.c49) (wideBack FastP.R3.c50) rfl)
  have h45 := (left 0 (wideBack FastP.R3.c48) h44 rfl)
  have h46 := (left 41 h43 h45 rfl)
  have h47 := (right 93 h42 h46 rfl)
  have h48 := (left 149 h39 h47 rfl)
  have h49 := (left 0 (wideBack FastP.R3.c51) (wideBack FastP.R3.c52) rfl)
  have h50 := (left 0 (wideBack FastP.R3.c53) (wideBack FastP.R3.c54) rfl)
  have h51 := (right 153 h49 h50 rfl)
  have h52 := (left 0 (wideBack FastP.R3.c55) (wideBack FastP.R3.c56) rfl)
  have h53 := (right 1 (wideBack FastP.R3.c57) (wideBack FastP.R3.c58) rfl)
  have h54 := (left 29 h52 h53 rfl)
  have h55 := (right 111 h51 h54 rfl)
  have h56 := (right 41 (wideBack FastP.R3.c59) (wideBack FastP.R3.c60) rfl)
  have h57 := (right 18 (wideBack FastP.R3.c61) (wideBack FastP.R3.c62) rfl)
  have h58 := (left 17 h56 h57 rfl)
  have h59 := (left 0 (wideBack FastP.R3.c63) (wideBack FastP.R3.c64) rfl)
  have h60 := (left 0 (wideBack FastP.R3.c66) (wideBack FastP.R3.c67) rfl)
  have h61 := (right 84 (wideBack FastP.R3.c65) h60 rfl)
  have h62 := (left 72 h59 h61 rfl)
  have h63 := (right 123 h58 h62 rfl)
  have h64 := (left 120 h55 h63 rfl)
  have h65 := (right 119 h48 h64 rfl)
  have h66 := (right 84 h32 h65 rfl)
  have h67 := (right 142 (wideBack FastP.R3.c68) (wideBack FastP.R3.c69) rfl)
  have h68 := (right 123 (wideBack FastP.R3.c70) (wideBack FastP.R3.c71) rfl)
  have h69 := (right 1 h67 h68 rfl)
  have h70 := (left 51 (wideBack FastP.R3.c72) (wideBack FastP.R3.c73) rfl)
  have h71 := (left 0 (wideBack FastP.R3.c74) (wideBack FastP.R3.c75) rfl)
  have h72 := (left 6 h70 h71 rfl)
  have h73 := (right 139 h69 h72 rfl)
  have h74 := (left 0 (wideBack FastP.R3.c76) (wideBack FastP.R3.c77) rfl)
  have h75 := (left 0 (wideBack FastP.R3.c78) (wideBack FastP.R3.c79) rfl)
  have h76 := (left 90 h74 h75 rfl)
  have h77 := (left 0 (wideBack FastP.R3.c80) (wideBack FastP.R3.c81) rfl)
  have h78 := (right 76 (wideBack FastP.R3.c83) (wideBack FastP.R3.c84) rfl)
  have h79 := (left 0 (wideBack FastP.R3.c82) h78 rfl)
  have h80 := (left 1 h77 h79 rfl)
  have h81 := (left 234 h76 h80 rfl)
  have h82 := (left 132 h73 h81 rfl)
  have h83 := (left 0 (wideBack FastP.R3.c85) (wideBack FastP.R3.c86) rfl)
  have h84 := (left 0 (wideBack FastP.R3.c87) (wideBack FastP.R3.c88) rfl)
  have h85 := (left 133 h83 h84 rfl)
  have h86 := (left 0 (wideBack FastP.R3.c89) (wideBack FastP.R3.c90) rfl)
  have h87 := (left 0 (wideBack FastP.R3.c91) (wideBack FastP.R3.c92) rfl)
  have h88 := (left 90 h86 h87 rfl)
  have h89 := (left 98 h85 h88 rfl)
  have h90 := (left 90 (wideBack FastP.R3.c93) (wideBack FastP.R3.c94) rfl)
  have h91 := (left 74 (wideBack FastP.R3.c95) (wideBack FastP.R3.c96) rfl)
  have h92 := (left 0 h90 h91 rfl)
  have h93 := (right 79 (wideBack FastP.R3.c97) (wideBack FastP.R3.c98) rfl)
  have h94 := (left 82 (wideBack FastP.R3.c100) (wideBack FastP.R3.c101) rfl)
  have h95 := (left 0 (wideBack FastP.R3.c99) h94 rfl)
  have h96 := (right 146 h93 h95 rfl)
  have h97 := (left 0 h92 h96 rfl)
  have h98 := (left 32 h89 h97 rfl)
  have h99 := (left 115 h82 h98 rfl)
  have h100 := (right 75 (wideBack FastP.R3.c102) (wideBack FastP.R3.c103) rfl)
  have h101 := (right 89 (wideBack FastP.R3.c104) (wideBack FastP.R3.c105) rfl)
  have h102 := (left 22 h100 h101 rfl)
  have h103 := (right 92 (wideBack FastP.R3.c106) (wideBack FastP.R3.c107) rfl)
  have h104 := (left 1 (wideBack FastP.R3.c108) (wideBack FastP.R3.c109) rfl)
  have h105 := (right 154 h103 h104 rfl)
  have h106 := (left 29 h102 h105 rfl)
  have h107 := (right 74 (wideBack FastP.R3.c110) (wideBack FastP.R3.c111) rfl)
  have h108 := (left 0 (wideBack FastP.R3.c112) (wideBack FastP.R3.c113) rfl)
  have h109 := (left 128 h107 h108 rfl)
  have h110 := (left 0 (wideBack FastP.R3.c114) (wideBack FastP.R3.c115) rfl)
  have h111 := (left 0 (wideBack FastP.R3.c117) (wideBack FastP.R3.c118) rfl)
  have h112 := (left 0 (wideBack FastP.R3.c116) h111 rfl)
  have h113 := (left 123 h110 h112 rfl)
  have h114 := (left 93 h109 h113 rfl)
  have h115 := (left 9 h106 h114 rfl)
  have h116 := (left 0 (wideBack FastP.R3.c119) (wideBack FastP.R3.c120) rfl)
  have h117 := (left 23 (wideBack FastP.R3.c121) (wideBack FastP.R3.c122) rfl)
  have h118 := (left 0 h116 h117 rfl)
  have h119 := (left 32 (wideBack FastP.R3.c123) (wideBack FastP.R3.c124) rfl)
  have h120 := (left 0 (wideBack FastP.R3.c126) (wideBack FastP.R3.c127) rfl)
  have h121 := (left 74 (wideBack FastP.R3.c125) h120 rfl)
  have h122 := (right 4 h119 h121 rfl)
  have h123 := (right 25 h118 h122 rfl)
  have h124 := (left 0 (wideBack FastP.R3.c128) (wideBack FastP.R3.c129) rfl)
  have h125 := (left 0 (wideBack FastP.R3.c130) (wideBack FastP.R3.c131) rfl)
  have h126 := (left 122 h124 h125 rfl)
  have h127 := (right 44 (wideBack FastP.R3.c132) (wideBack FastP.R3.c133) rfl)
  have h128 := (left 74 (wideBack FastP.R3.c135) (wideBack FastP.R3.c136) rfl)
  have h129 := (left 0 (wideBack FastP.R3.c134) h128 rfl)
  have h130 := (right 8 h127 h129 rfl)
  have h131 := (left 75 h126 h130 rfl)
  have h132 := (right 122 h123 h131 rfl)
  have h133 := (left 238 h115 h132 rfl)
  have h134 := (left 57 h99 h133 rfl)
  have h135 := (right 145 h66 h134 rfl)
  have h136 := (right 78 (wideBack FastP.R3.c137) (wideBack FastP.R3.c138) rfl)
  have h137 := (left 0 (wideBack FastP.R3.c139) (wideBack FastP.R3.c140) rfl)
  have h138 := (left 1 h136 h137 rfl)
  have h139 := (right 80 (wideBack FastP.R3.c141) (wideBack FastP.R3.c142) rfl)
  have h140 := (right 16 (wideBack FastP.R3.c143) (wideBack FastP.R3.c144) rfl)
  have h141 := (left 17 h139 h140 rfl)
  have h142 := (left 91 h138 h141 rfl)
  have h143 := (right 3 (wideBack FastP.R3.c145) (wideBack FastP.R3.c146) rfl)
  have h144 := (right 107 (wideBack FastP.R3.c147) (wideBack FastP.R3.c148) rfl)
  have h145 := (right 50 h143 h144 rfl)
  have h146 := (left 38 (wideBack FastP.R3.c149) (wideBack FastP.R3.c150) rfl)
  have h147 := (left 74 (wideBack FastP.R3.c152) (wideBack FastP.R3.c153) rfl)
  have h148 := (left 0 (wideBack FastP.R3.c151) h147 rfl)
  have h149 := (left 59 h146 h148 rfl)
  have h150 := (right 25 h145 h149 rfl)
  have h151 := (left 2 h142 h150 rfl)
  have h152 := (left 5 (wideBack FastP.R3.c154) (wideBack FastP.R3.c155) rfl)
  have h153 := (left 58 (wideBack FastP.R3.c156) (wideBack FastP.R3.c157) rfl)
  have h154 := (right 32 h152 h153 rfl)
  have h155 := (left 0 (wideBack FastP.R3.c158) (wideBack FastP.R3.c159) rfl)
  have h156 := (right 78 (wideBack FastP.R3.c160) (wideBack FastP.R3.c161) rfl)
  have h157 := (left 0 h155 h156 rfl)
  have h158 := (left 223 h154 h157 rfl)
  have h159 := (left 0 (wideBack FastP.R3.c162) (wideBack FastP.R3.c163) rfl)
  have h160 := (right 114 (wideBack FastP.R3.c164) (wideBack FastP.R3.c165) rfl)
  have h161 := (left 79 h159 h160 rfl)
  have h162 := (left 0 (wideBack FastP.R3.c166) (wideBack FastP.R3.c167) rfl)
  have h163 := (left 0 (wideBack FastP.R3.c169) (wideBack FastP.R3.c170) rfl)
  have h164 := (left 0 (wideBack FastP.R3.c168) h163 rfl)
  have h165 := (left 224 h162 h164 rfl)
  have h166 := (left 81 h161 h165 rfl)
  have h167 := (right 138 h158 h166 rfl)
  have h168 := (right 71 h151 h167 rfl)
  have h169 := (right 73 (wideBack FastP.R3.c171) (wideBack FastP.R3.c172) rfl)
  have h170 := (right 75 (wideBack FastP.R3.c173) (wideBack FastP.R3.c174) rfl)
  have h171 := (left 13 h169 h170 rfl)
  have h172 := (left 0 (wideBack FastP.R3.c175) (wideBack FastP.R3.c176) rfl)
  have h173 := (left 0 (wideBack FastP.R3.c177) (wideBack FastP.R3.c178) rfl)
  have h174 := (left 96 h172 h173 rfl)
  have h175 := (left 129 h171 h174 rfl)
  have h176 := (left 0 (wideBack FastP.R3.c179) (wideBack FastP.R3.c180) rfl)
  have h177 := (right 15 (wideBack FastP.R3.c181) (wideBack FastP.R3.c182) rfl)
  have h178 := (left 0 h176 h177 rfl)
  have h179 := (left 0 (wideBack FastP.R3.c183) (wideBack FastP.R3.c184) rfl)
  have h180 := (right 111 (wideBack FastP.R3.c186) (wideBack FastP.R3.c187) rfl)
  have h181 := (left 0 (wideBack FastP.R3.c185) h180 rfl)
  have h182 := (left 39 h179 h181 rfl)
  have h183 := (left 134 h178 h182 rfl)
  have h184 := (left 123 h175 h183 rfl)
  have h185 := (right 115 (wideBack FastP.R3.c188) (wideBack FastP.R3.c189) rfl)
  have h186 := (right 93 (wideBack FastP.R3.c190) (wideBack FastP.R3.c191) rfl)
  have h187 := (left 28 h185 h186 rfl)
  have h188 := (left 1 (wideBack FastP.R3.c192) (wideBack FastP.R3.c193) rfl)
  have h189 := (left 0 (wideBack FastP.R3.c195) (wideBack FastP.R3.c196) rfl)
  have h190 := (right 57 (wideBack FastP.R3.c194) h189 rfl)
  have h191 := (left 0 h188 h190 rfl)
  have h192 := (left 166 h187 h191 rfl)
  have h193 := (left 0 (wideBack FastP.R3.c197) (wideBack FastP.R3.c198) rfl)
  have h194 := (left 0 (wideBack FastP.R3.c199) (wideBack FastP.R3.c200) rfl)
  have h195 := (left 13 h193 h194 rfl)
  have h196 := (left 0 (wideBack FastP.R3.c201) (wideBack FastP.R3.c202) rfl)
  have h197 := (left 90 (wideBack FastP.R3.c204) (wideBack FastP.R3.c205) rfl)
  have h198 := (left 0 (wideBack FastP.R3.c203) h197 rfl)
  have h199 := (left 90 h196 h198 rfl)
  have h200 := (left 0 h195 h199 rfl)
  have h201 := (right 280 h192 h200 rfl)
  have h202 := (right 40 h184 h201 rfl)
  have h203 := (right 68 h168 h202 rfl)
  have h204 := (right 87 (wideBack FastP.R3.c206) (wideBack FastP.R3.c207) rfl)
  have h205 := (left 0 (wideBack FastP.R3.c208) (wideBack FastP.R3.c209) rfl)
  have h206 := (left 145 h204 h205 rfl)
  have h207 := (left 0 (wideBack FastP.R3.c210) (wideBack FastP.R3.c211) rfl)
  have h208 := (left 0 (wideBack FastP.R3.c212) (wideBack FastP.R3.c213) rfl)
  have h209 := (right 92 h207 h208 rfl)
  have h210 := (left 192 h206 h209 rfl)
  have h211 := (left 0 (wideBack FastP.R3.c214) (wideBack FastP.R3.c215) rfl)
  have h212 := (left 0 (wideBack FastP.R3.c216) (wideBack FastP.R3.c217) rfl)
  have h213 := (left 74 h211 h212 rfl)
  have h214 := (left 74 (wideBack FastP.R3.c218) (wideBack FastP.R3.c219) rfl)
  have h215 := (left 90 (wideBack FastP.R3.c221) (wideBack FastP.R3.c222) rfl)
  have h216 := (left 0 (wideBack FastP.R3.c220) h215 rfl)
  have h217 := (right 135 h214 h216 rfl)
  have h218 := (left 23 h213 h217 rfl)
  have h219 := (left 123 h210 h218 rfl)
  have h220 := (right 66 (wideBack FastP.R3.c223) (wideBack FastP.R3.c224) rfl)
  have h221 := (left 0 (wideBack FastP.R3.c225) (wideBack FastP.R3.c226) rfl)
  have h222 := (right 165 h220 h221 rfl)
  have h223 := (right 38 (wideBack FastP.R3.c227) (wideBack FastP.R3.c228) rfl)
  have h224 := (left 0 (wideBack FastP.R3.c229) (wideBack FastP.R3.c230) rfl)
  have h225 := (left 113 h223 h224 rfl)
  have h226 := (left 2 h222 h225 rfl)
  have h227 := (right 40 (wideBack FastP.R3.c231) (wideBack FastP.R3.c232) rfl)
  have h228 := (left 74 (wideBack FastP.R3.c233) (wideBack FastP.R3.c234) rfl)
  have h229 := (right 7 h227 h228 rfl)
  have h230 := (chain (wideBack FastP.R3.c235) (wideBack FastP.R3.c236))
  have h231 := (left 0 (wideBack FastP.R3.c238) (wideBack FastP.R3.c239) rfl)
  have h232 := (right 81 (wideBack FastP.R3.c237) h231 rfl)
  have h233 := (left 0 h230 h232 rfl)
  have h234 := (right 47 h229 h233 rfl)
  have h235 := (left 76 h226 h234 rfl)
  have h236 := (left 15 h219 h235 rfl)
  have h237 := (left 0 (wideBack FastP.R3.c240) (wideBack FastP.R3.c241) rfl)
  have h238 := (left 0 (wideBack FastP.R3.c242) (wideBack FastP.R3.c243) rfl)
  have h239 := (left 90 h237 h238 rfl)
  have h240 := (left 0 (wideBack FastP.R3.c244) (wideBack FastP.R3.c245) rfl)
  have h241 := (left 30 (wideBack FastP.R3.c246) (wideBack FastP.R3.c247) rfl)
  have h242 := (left 69 h240 h241 rfl)
  have h243 := (left 120 h239 h242 rfl)
  have h244 := (right 59 (wideBack FastP.R3.c248) (wideBack FastP.R3.c249) rfl)
  have h245 := (left 55 (wideBack FastP.R3.c250) (wideBack FastP.R3.c251) rfl)
  have h246 := (right 69 h244 h245 rfl)
  have h247 := (right 21 (wideBack FastP.R3.c252) (wideBack FastP.R3.c253) rfl)
  have h248 := (left 50 (wideBack FastP.R3.c255) (wideBack FastP.R3.c256) rfl)
  have h249 := (right 64 (wideBack FastP.R3.c254) h248 rfl)
  have h250 := (left 56 h247 h249 rfl)
  have h251 := (right 22 h246 h250 rfl)
  have h252 := (left 0 h243 h251 rfl)
  have h253 := (right 68 (wideBack FastP.R3.c257) (wideBack FastP.R3.c258) rfl)
  have h254 := (left 0 (wideBack FastP.R3.c259) (wideBack FastP.R3.c260) rfl)
  have h255 := (right 103 h253 h254 rfl)
  have h256 := (left 0 (wideBack FastP.R3.c261) (wideBack FastP.R3.c262) rfl)
  have h257 := (left 0 (wideBack FastP.R3.c264) (wideBack FastP.R3.c265) rfl)
  have h258 := (left 101 (wideBack FastP.R3.c263) h257 rfl)
  have h259 := (right 30 h256 h258 rfl)
  have h260 := (left 44 h255 h259 rfl)
  have h261 := (left 0 (wideBack FastP.R3.c266) (wideBack FastP.R3.c267) rfl)
  have h262 := (left 0 (wideBack FastP.R3.c268) (wideBack FastP.R3.c269) rfl)
  have h263 := (right 155 h261 h262 rfl)
  have h264 := (right 12 (wideBack FastP.R3.c270) (wideBack FastP.R3.c271) rfl)
  have h265 := (left 41 (wideBack FastP.R3.c273) (wideBack FastP.R3.c274) rfl)
  have h266 := (left 0 (wideBack FastP.R3.c272) h265 rfl)
  have h267 := (left 31 h264 h266 rfl)
  have h268 := (left 44 h263 h267 rfl)
  have h269 := (left 85 h260 h268 rfl)
  have h270 := (left 19 h252 h269 rfl)
  have h271 := (left 121 h236 h270 rfl)
  have h272 := (left 86 h203 h271 rfl)
  have h273 := (chain h135 h272)
  exact h273
