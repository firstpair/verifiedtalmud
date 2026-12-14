import VerifiedTalmud.Catalog
/-! 52b:2–5. The flags mark rings made from human ornaments, rings by which a person leads the animal, and the view of Rav Yosef. Rabbi Yitzḥak Nappaḥa gives the first reason and Rav Yosef the second. The first flag marks a ring attached to the vessel and the second that it is welded. Rabbi Ami says the immersion in place is valid when the rings are welded. -/
namespace Talmud.AnimalRingsAndWeldedJoints
open Catalog

def paragraph2 : List String := ["א\"ר", "יצחק", "(נפחא)", "בבאין", "מנוי", "אדם", "לנוי", "בהמה"]
def paragraph3 : List String := ["ורב", "יוסף", "אמר", "הואיל", "ואדם", "מושך", "בהם", "את", "הבהמה", "מי", "לא", "תניא", "מקל", "של", "בהמה", "של", "מתכת", "מקבל", "טומאה", "מה", "טעם", "הואיל", "ואדם", "רודה", "בהן", "ה\"נ", "הואיל", "ואדם", "מושך", "בהן:"]
def paragraph4 : List String := ["וטובלן", "במקומן:", "והאיכא", "חציצה"]
def paragraph5 : List String := ["א\"ר", "אמי", "בשריתכן"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev susceptible (fromHumanOrnament humanPulls yosefView : Bool) := if yosefView then humanPulls else fromHumanOrnament
abbrev interposes (attached welded : Bool) := attached && !welded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 1).take 3 = ["יצחק", "(נפחא)", "בבאין"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 3 = ["ורב", "יוסף", "אמר"]) else
  if p = «rabbi-ammi» then decide ((words.drop 43).take 2 = ["אמי", "בשריתכן"]) else
  false

theorem textualCase (o p : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 11).take 6 = ["הואיל", "ואדם", "מושך", "בהם", "את", "הבהמה"]) ∧
    (susceptible o p true = p ∧ susceptible o p false = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases p <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 40).take 2 = ["והאיכא", "חציצה"] ∧
     (words.drop 44).take 1 = ["בשריתכן"]) ∧
    (interposes a true = false ∧ interposes true false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AnimalRingsAndWeldedJoints
