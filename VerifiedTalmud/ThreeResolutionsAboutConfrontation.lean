import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6b:8–10. Compare the subject-based distinction with the alternate distinction supported by Rav Huna. Hold the matter personal. Represent the alternative qualification as excluding even a completely righteous person during the other party’s good fortune. -/
namespace Talmud.ThreeResolutionsAboutConfrontation
open Catalog

def paragraph8 : List String := ["לא", "קשיא", "הא", "במילי", "דידיה", "הא", "במילי", "דשמיא"]
def paragraph9 : List String := ["ואיבעית", "אימא", "הא", "והא", "במילי", "דידיה", "ולא", "קשיא", "הא", "בצדיק", "גמור", "הא", "בצדיק", "שאינו", "גמור", "דאמר", "רב", "הונא", "מאי", "דכתיב", "(חבקוק", "א,", "יג)", "למה", "תביט", "בוגדים", "תחריש", "בבלע", "רשע", "צדיק", "ממנו", "צדיק", "ממנו", "בולע", "צדיק", "גמור", "אינו", "בולע"]
def paragraph10 : List String := ["ואי", "בעית", "אימא", "שעה", "משחקת", "לו", "שאני:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev byMatter (religious : Bool) := religious
abbrev byStanding (complete : Bool) := complete
abbrev withFortune (complete prosperous : Bool) := complete && !prosperous

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 24).take 2 = ["רב", "הונא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «habakkuk» then decide ((paragraph9.drop 20).take 1 = ["(חבקוק"]) else
  false

theorem textualCase (c : Bool) :
    (participant «habakkuk» = true) ∧
    ((inPassage «rav-huna» = true ∧
     (words.drop 2).take 6 = ["הא", "במילי", "דידיה", "הא", "במילי", "דשמיא"] ∧
     (words.drop 16).take 7 = ["הא", "בצדיק", "גמור", "הא", "בצדיק", "שאינו", "גמור"] ∧
     (words.drop 23).take 3 = ["דאמר", "רב", "הונא"]) ∧
    (byMatter false ≠ byStanding c ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c p : Bool) :
    (participant «habakkuk» = true) ∧
    ((inPassage «rav-huna» = true ∧
     (words.drop 39).take 7 = ["צדיק", "ממנו", "בולע", "צדיק", "גמור", "אינו", "בולע"] ∧
     (words.drop 49).take 4 = ["שעה", "משחקת", "לו", "שאני:"]) ∧
    (byStanding c ≠ withFortune c p ↔ c = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.ThreeResolutionsAboutConfrontation
