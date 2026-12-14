import VerifiedTalmud.Catalog
/-! 121b:1–2. The verses are read together: only when the last of that generation had died did God speak to Moses again. Jeroboam posted them so that Israel would not go up for the festival, and Hoshea son of Elah removed them. -/
namespace Talmud.HosheaRemovedTheRoadGuards
open Catalog

def paragraph1 : List String := ["לא", "היה", "דיבור", "עם", "משה", "שנאמר", "(דברים", "ב,", "טז)", "ויהי", "כאשר", "תמו", "כל", "אנשי", "המלחמה", "למות", "מקרב", "העם", "וסמיך", "ליה", "וידבר", "ה'", "אלי", "לאמר", "אלי", "היה", "הדיבור"]
def paragraph2 : List String := ["עולא", "אמר", "יום", "שביטל", "בו", "הושע", "בן", "אלה", "פרדסאות", "שהושיב", "ירבעם", "על", "הדרכים", "שלא", "יעלו", "ישראל", "לרגל"]

def words : List String := paragraph1 ++ paragraph2
abbrev spokenTo (warriorsRemaining : Nat) : Option Person := if warriorsRemaining = 0 then some «moses» else none
abbrev posted : Person := «yerovam-(son-of-nebat)»
abbrev removed : Person := «hosea-the-son-of-elah»
abbrev roadsOpen (guardsPosted guardsRemoved : Bool) := !guardsPosted || guardsRemoved

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 27).take 2 = ["עולא", "אמר"]) else
  if p = «hosea-the-son-of-elah» then decide ((words.drop 32).take 3 = ["הושע", "בן", "אלה"]) else
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 37).take 1 = ["ירבעם"]) else
  if p = «moses» then decide ((words.drop 3).take 2 = ["עם", "משה"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «hosea-the-son-of-elah» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «moses» = true ∧
     (words.drop 11).take 4 = ["תמו", "כל", "אנשי", "המלחמה"] ∧
     (words.drop 24).take 3 = ["אלי", "היה", "הדיבור"]) ∧
    (spokenTo 0 = some «moses» ∧ spokenTo 1 = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «hosea-the-son-of-elah» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «moses» = true ∧
     (words.drop 30).take 10 = ["שביטל", "בו", "הושע", "בן", "אלה", "פרדסאות", "שהושיב", "ירבעם", "על", "הדרכים"]) ∧
    (posted = «yerovam-(son-of-nebat)» ∧ removed = «hosea-the-son-of-elah» ∧ roadsOpen true true = true ∧ roadsOpen true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HosheaRemovedTheRoadGuards
