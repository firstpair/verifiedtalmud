import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 98a:13–14. The first flag selects the reading “the mouth above,” the others say the patient is mute or barren. One reading heals the mouth above, speech; the other the mouth below, the womb. Which Sage holds which is not stated. Ḥizkiya says the leaves open the mouth of the mute, Bar Kappara the mouth of barren women: the two readings of the preceding dispute. Ḥizkiya is taken to be Ḥizkiya son of Rabbi Ḥiyya, Bar Kappara’s usual partner. -/
namespace Talmud.LeavesForTheUpperAndLowerMouth
open Catalog

def paragraph13 : List String := ["(יחזקאל", "מז,", "יב)", "ועלהו", "לתרופה", "רב", "חסדא", "ורב", "יצחק", "בר", "אבדימי"]
def paragraph14 : List String := ["חד", "אמר", "להתיר", "פה", "שלמעלה", "וחד", "אמר", "להתיר", "פה", "שלמטה", "איתמר", "חזקיה", "אמר", "להתיר", "פה", "אלמים", "בר", "קפרא", "אמר", "להתיר", "פה", "עקרות"]

def words : List String := paragraph13 ++ paragraph14
abbrev cures (upperView mute barren : Bool) := if upperView then mute else barren

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 4 = ["ועלהו", "לתרופה", "רב", "חסדא"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 7).take 4 = ["ורב", "יצחק", "בר", "אבדימי"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 22).take 3 = ["חזקיה", "אמר", "להתיר"]) else
  if p = «bar-kappara» then decide ((words.drop 27).take 3 = ["בר", "קפרא", "אמר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ezekiel» then decide ((paragraph13.drop 0).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (u m b : Bool) :
    (participant «ezekiel» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 3).take 8 = ["ועלהו", "לתרופה", "רב", "חסדא", "ורב", "יצחק", "בר", "אבדימי"]) ∧
    (cures u m b = true ↔ (u = true ∧ m = true) ∨ (u = false ∧ b = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> cases m <;> cases b <;> decide

theorem consequence (m b : Bool) :
    (participant «ezekiel» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 22).take 5 = ["חזקיה", "אמר", "להתיר", "פה", "אלמים"]) ∧
    (cures true m b = m ∧ cures false m b = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

end Talmud.LeavesForTheUpperAndLowerMouth
