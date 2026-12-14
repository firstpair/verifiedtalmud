import VerifiedTalmud.Catalog
/-! 87a:4–6. The first flag records that midnight has passed, the second that the limbs were then on top of the altar. Rav Yosef suggests that midnight counts wherever they are. A true flag marks fatty limbs. Abaye confines the dispute to them once the ruling follows Rav Yosef. -/
namespace Talmud.MidnightOnTheAltar
open Catalog

def paragraph4 : List String := ["מתקיף", "לה", "רב", "יוסף", "ומאן", "לימא", "לן", "דחצות", "בראש", "המזבח", "משויא", "להו", "עיכול", "דילמא", "כל", "היכא", "דמשכחא", "להו", "משויא", "להו", "עיכול", "שלחו", "מתם", "הלכתא", "כרב", "יוסף"]
def paragraph5 : List String := ["איתמר", "נמי", "א\"ר", "חייא", "בר", "אבא", "פירשו", "קודם", "חצות", "והחזירן", "אחר", "חצות", "לא", "נהנין", "ולא", "מועלין", "וכן", "תנא", "בר", "קפרא", "פירשו", "קודם", "חצות", "והחזירן", "לאחר", "חצות", "יוצאין", "מידי", "מעילה"]
def paragraph6 : List String := ["א\"ל", "רב", "פפא", "לאביי", "וכי", "מאחר", "דשלחו", "מתם", "הילכתא", "כרב", "יוסף", "וא\"ר", "חייא", "בר", "אבא", "וכן", "תני", "בר", "קפרא", "רבה", "ורב", "חסדא", "במאי", "פליגי", "אמר", "ליה", "בשמנים"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev consumed (passedMidnight _onAltar : Bool) := passedMidnight
abbrev disputeRemains (fatty : Bool) := fatty

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 1 = ["יוסף"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 29).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «bar-kappara» then decide ((words.drop 44).take 2 = ["בר", "קפרא"]) else
  if p = «rav-pappa» then decide ((words.drop 57).take 1 = ["פפא"]) else
  if p = «abaye» then decide ((words.drop 58).take 1 = ["לאביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 74).take 1 = ["רבה"]) else
  if p = «rav-chisda» then decide ((words.drop 76).take 1 = ["חסדא"]) else
  false

theorem textualCase (m a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 13).take 8 = ["דילמא", "כל", "היכא", "דמשכחא", "להו", "משויא", "להו", "עיכול"]) ∧
    (consumed m a = consumed m b) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 74).take 5 = ["רבה", "ורב", "חסדא", "במאי", "פליגי"] ∧
     (words.drop 81).take 1 = ["בשמנים"]) ∧
    (disputeRemains f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MidnightOnTheAltar
