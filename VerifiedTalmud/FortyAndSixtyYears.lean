import VerifiedTalmud.Catalog
/-! 38b:8. For a single date of introduction from Egypt, the reports of forty years by Rabbi Yoḥanan and sixty by Rabba bar bar Ḥana are compatible exactly when the reports are twenty years apart. If the shorter report precedes the longer by twenty years, the two reconstructed dates of origin must agree. The argument does not set a calendar year. -/
namespace Talmud.FortyAndSixtyYears
open Catalog

def words : List String := ["תניא", "היא", "המטליא", "היא", "פשליא", "היא", "שיעתא", "מאי", "שיעתא", "ארבב\"ח", "אמר", "רבי", "יוחנן", "הא", "ארבעין", "שנין", "דנפיק", "האי", "עובדא", "ממצרים", "ורבה", "בר", "בר", "חנה", "דידיה", "אמר", "הא", "שתין", "שנין", "דנפיק", "האי", "עובדא", "ממצרים", "ולא", "פליגי", "מר", "בשניה", "ומר", "בשניה"]

def elapsed (event report span : Nat) := event + span = report

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 20).take 4 = ["ורבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (e a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 13).take 7 = ["הא", "ארבעין", "שנין", "דנפיק", "האי", "עובדא", "ממצרים"] ∧
     (words.drop 26).take 7 = ["הא", "שתין", "שנין", "דנפיק", "האי", "עובדא", "ממצרים"] ∧
     (words.drop 33).take 6 = ["ולא", "פליגי", "מר", "בשניה", "ומר", "בשניה"]) ∧
    (elapsed e a 40 → (elapsed e b 60 ↔ b = a + 20)) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed
  omega

theorem consequence (e f a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 14).take 2 = ["ארבעין", "שנין"] ∧
     (words.drop 27).take 2 = ["שתין", "שנין"] ∧
     (words.drop 35).take 4 = ["מר", "בשניה", "ומר", "בשניה"]) ∧
    (elapsed e a 40 → elapsed f b 60 → b = a + 20 → e = f) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed
  omega

end Talmud.FortyAndSixtyYears
