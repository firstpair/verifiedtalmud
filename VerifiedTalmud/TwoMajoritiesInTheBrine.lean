import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 22a:9–10. In the explanation of the report by Resh Lakish in Yehuda Nesia’s name, water is purified by contact or a minority of water is nullified by brine. Give each branch a strict majority. A tie remains outside these branches. Test dependence of the two arguments alone. Omission of contact in the second explanation is not a ruling permitting its omission in practice. -/
namespace Talmud.TwoMajoritiesInTheBrine
open Catalog

def paragraph9 : List String := ["אמר", "ריש", "לקיש", "משום", "רבי", "יהודה", "נשיאה", "הלוקח", "ציר", "מעם", "הארץ", "משיקו", "במים", "וטהור"]
def paragraph10 : List String := ["ממה", "נפשך", "אי", "מיא", "רובא", "נינהו", "כיון", "דעביד", "להו", "השקה", "טהרי", "להו", "ואי", "רובא", "ציר", "נינהו", "ציר", "לא", "בר", "קבולי", "טומאה", "הוא", "מאי", "איכא", "משום", "הנך", "מיעוטא", "דמיא", "הנך", "בטלו", "להו", "ברובא"]
def words : List String := paragraph9 ++ paragraph10

def explained (water brine : Nat) (touch : Bool) :=
  (brine < water ∧ touch = true) ∨ water < brine

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yehuda-nesia-brine» then decide ((words.drop 4).take 3 = ["רבי", "יהודה", "נשיאה"]) else
  false

theorem exhaustion (w b : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehuda-nesia-brine» = true ∧
     (words.drop 3).take 11 = ["משום", "רבי", "יהודה", "נשיאה", "הלוקח", "ציר", "מעם", "הארץ", "משיקו", "במים", "וטהור"] ∧
     (words.drop 16).take 4 = ["אי", "מיא", "רובא", "נינהו"] ∧
     (words.drop 26).take 4 = ["ואי", "רובא", "ציר", "נינהו"]) ∧
    (explained w b true ↔ w ≠ b) := by
  refine ⟨by decide, ?_⟩
  simp [explained] <;> omega

theorem whichUsesContact (w b : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehuda-nesia-brine» = true ∧
     (words.drop 11).take 3 = ["משיקו", "במים", "וטהור"] ∧
     (words.drop 20).take 6 = ["כיון", "דעביד", "להו", "השקה", "טהרי", "להו"] ∧
     (words.drop 42).take 4 = ["הנך", "בטלו", "להו", "ברובא"]) ∧
    ((explained w b true ∧ ¬ explained w b false) ↔ b < w) := by
  refine ⟨by decide, ?_⟩
  simp [explained] <;> omega

end Talmud.TwoMajoritiesInTheBrine
