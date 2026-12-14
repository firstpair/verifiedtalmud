import VerifiedTalmud.Catalog
/-! 51b:15. The flags mark an item inside the hangings and an ornamental item. Rav Asi bar Ḥiyya, who states the rule, has no catalog entry. The flag marks Peor or Mercury. -/
namespace Talmud.WithinTheHangings
open Catalog

def words : List String := ["אמר", "רב", "אסי", "בר", "חייא", "כל", "שהוא", "לפנים", "מן", "הקלקלין", "אפי'", "מים", "ומלח", "אסור", "חוץ", "לקלקלין", "דבר", "של", "נוי", "אסור", "שאינו", "של", "נוי", "מותר", "א\"ר", "יוסי", "בר", "חנינא", "נקטינן", "אין", "קלקלין", "לא", "לפעור", "ולא", "למרקוליס"]

abbrev forbidden (inside ornament : Bool) := inside || ornament
abbrev hasHangings (peorOrMercury : Bool) := !peorOrMercury

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 25).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (i o : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 16).take 8 = ["דבר", "של", "נוי", "אסור", "שאינו", "של", "נוי", "מותר"]) ∧
    (forbidden i o = false ↔ i = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 29).take 6 = ["אין", "קלקלין", "לא", "לפעור", "ולא", "למרקוליס"]) ∧
    (hasHangings p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WithinTheHangings
