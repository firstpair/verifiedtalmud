import VerifiedTalmud.Catalog
/-! 11a:9–11. The first flag marks roofing laid over plants still attached to the ground, the second either cutting them or having more fit roofing than plants. The mishna makes the sukka fit only with the second. Rav Yosef cites Rav before Rav Huna. The first flag marks the cutting, the second shaking the branches so that an act is done with them. -/
namespace Talmud.CutVinesMustBeShaken
open Catalog

def paragraph9 : List String := ["מתני׳", "הדלה", "עליה", "את", "הגפן", "ואת", "הדלעת", "ואת", "הקיסוס", "וסיכך", "על", "גבה", "פסולה", "ואם", "היה", "סיכוך", "הרבה", "מהן", "או", "שקצצן", "כשרה"]
def paragraph10 : List String := ["זה", "הכלל", "כל", "שהוא", "מקבל", "טומאה", "ואין", "גידולו", "מן", "הארץ", "אין", "מסככין", "בו", "וכל", "דבר", "שאינו", "מקבל", "טומאה", "וגידולו", "מן", "הארץ", "מסככין", "בו:"]
def paragraph11 : List String := ["גמ׳", "יתיב", "רב", "יוסף", "קמיה", "דרב", "הונא", "ויתיב", "וקאמר", "או", "שקצצן", "כשרה", "ואמר", "רב", "צריך", "לנענע"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev fitTrellis (attachedUnder cutOrMajority : Bool) := !attachedUnder || cutOrMajority
abbrev fitAfterCut (cut shaken : Bool) := cut && shaken

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 45).take 3 = ["יתיב", "רב", "יוסף"]) else
  if p = «rav-huna» then decide ((words.drop 48).take 3 = ["קמיה", "דרב", "הונא"]) else
  if p = «rav» then decide ((words.drop 56).take 3 = ["ואמר", "רב", "צריך"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 1).take 12 = ["הדלה", "עליה", "את", "הגפן", "ואת", "הדלעת", "ואת", "הקיסוס", "וסיכך", "על", "גבה", "פסולה"]) ∧
    (fitTrellis true false = false ∧ fitTrellis true true = true ∧ fitTrellis false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 56).take 4 = ["ואמר", "רב", "צריך", "לנענע"]) ∧
    (fitAfterCut true false = false ∧ fitAfterCut true true = true ∧ fitAfterCut false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CutVinesMustBeShaken
