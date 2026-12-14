import VerifiedTalmud.Catalog
/-! 158b:1–2. The number selects the view: 0 Rabbi Yohanan, 1 Rabbi Elazar, 2 Reish Lakish; the result is the halves of the property for the husband’s heirs and the wife’s heirs. Rabbi Yohanan gives it to the husband’s heirs, Rabbi Elazar to the wife’s. With the same coding: they divide, since both come to inherit; Bar Kappara taught the same. The plain Rabbi Elazar who disputes Rabbi Yohanan is taken to be Rabbi Elazar ben Pedat. -/
namespace Talmud.HusbandsHeirsOrWifesHeirs
open Catalog

def paragraph1 : List String := ["גמ׳", "בחזקת", "מי", "ר'", "יוחנן", "אמר", "בחזקת", "יורשי", "הבעל", "ור'", "אלעזר", "אמר", "בחזקת", "יורשי", "האשה"]
def paragraph2 : List String := ["ור'", "שמעון", "בן", "לקיש", "משום", "בר", "קפרא", "אמר", "יחלוקו", "וכן", "תני", "בר", "קפרא", "הואיל", "והללו", "באין", "לירש", "והללו", "באין", "לירש", "יחלוקו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev heirsShare (view : Nat) : Nat × Nat := if view = 0 then (2, 0) else if view = 1 then (0, 2) else (1, 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["יוחנן", "אמר", "בחזקת"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 10).take 3 = ["אלעזר", "אמר", "בחזקת"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 4 = ["שמעון", "בן", "לקיש", "משום"]) else
  if p = «bar-kappara» then decide ((words.drop 25).take 3 = ["תני", "בר", "קפרא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 4).take 5 = ["יוחנן", "אמר", "בחזקת", "יורשי", "הבעל"]) ∧
    (heirsShare 0 = (2, 0) ∧ heirsShare 1 = (0, 2)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 28).take 8 = ["הואיל", "והללו", "באין", "לירש", "והללו", "באין", "לירש", "יחלוקו:"]) ∧
    (heirsShare 2 = (1, 1) ∧ (heirsShare 2).1 = (heirsShare 2).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HusbandsHeirsOrWifesHeirs
