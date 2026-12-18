import VerifiedTalmud.Catalog
/-! 11a:24. Model Jeremiah as the named prophetic source for the Babylonian yoke. The baraita’s claim of universal rule is the subject of the citation. Absence of a new prophetic citation here means the prior discussion is invoked for Ahasuerus. -/
namespace Talmud.TwoSourcesForTheKingsInTheBaraita
open Catalog

def words : List String := ["נבוכדנצר", "דכתיב", "(ירמיהו", "כז,", "ח)", "והיה", "הגוי", "והממלכה", "אשר", "לא", "יתן", "את", "צוארו", "בעול", "מלך", "בבל", "אחשורוש", "הא", "דאמרן"]

abbrev evidence1581 (p : Person) := if p == «nebuchadnezzar» then some «jeremiah» else none
abbrev earlier1581 (p : Person) := p == «ahasuerus»

def inPassage (p : Person) : Bool :=
  if p = «nebuchadnezzar» then decide ((words.drop 0).take 1 = ["נבוכדנצר"]) else
  if p = «jeremiah» then decide ((words.drop 2).take 1 = ["(ירמיהו"]) else
  if p = «ahasuerus» then decide ((words.drop 16).take 1 = ["אחשורוש"]) else
  false

theorem textualCase  :
    (inPassage «nebuchadnezzar» = true ∧
     inPassage «jeremiah» = true ∧
     inPassage «ahasuerus» = true ∧
     (words.drop 0).take 5 = ["נבוכדנצר", "דכתיב", "(ירמיהו", "כז,", "ח)"]) ∧
    (evidence1581 «nebuchadnezzar» = some «jeremiah» ∧ earlier1581 «nebuchadnezzar» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «nebuchadnezzar» = true ∧
     inPassage «jeremiah» = true ∧
     inPassage «ahasuerus» = true ∧
     (words.drop 16).take 3 = ["אחשורוש", "הא", "דאמרן"]) ∧
    (earlier1581 «ahasuerus» = true ∧ evidence1581 «ahasuerus» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoSourcesForTheKingsInTheBaraita
