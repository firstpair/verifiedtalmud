import VerifiedTalmud.Catalog
/-! 79b:1–2. Flags: the altar’s share, the Temple standing, and Rabbi Yehuda HaNasi’s view. The congregation’s share is never permitted in either view. Only the altar’s share, and only when the Temple does not stand. -/
namespace Talmud.ShareOfTheAltarInTheGibeonites
open Catalog

def paragraph1 : List String := ["בימי", "רבי", "בקשו", "להתיר", "נתינים", "אמר", "להם", "רבי", "חלקנו", "נתיר", "חלק", "מזבח", "מי", "יתיר"]
def paragraph2 : List String := ["ופליגא", "דר'", "חייא", "בר", "אבא", "דאמר", "ר'", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "חלק", "עדה", "לעולם", "אסור", "חלק", "מזבח", "בזמן", "שבית", "המקדש", "קיים", "אסור", "אין", "בית", "המקדש", "קיים", "שרי:"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted (altarShare templeStands followsRabbi : Bool) := altarShare && !templeStands && !followsRabbi

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 5).take 4 = ["אמר", "להם", "רבי", "חלקנו"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 19).take 5 = ["דאמר", "ר'", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 4 = ["אמר", "ר'", "יוחנן", "חלק"]) else
  false

theorem textualCase (a t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 6 = ["חלקנו", "נתיר", "חלק", "מזבח", "מי", "יתיר"]) ∧
    (permitted a t true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

theorem consequence (a t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 4 = ["אין", "בית", "המקדש", "קיים"]) ∧
    (permitted a t false = true ↔ a = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

end Talmud.ShareOfTheAltarInTheGibeonites
