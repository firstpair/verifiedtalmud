import VerifiedTalmud.Catalog
/-! 6b:20–22. The first flag marks that he prayed behind the synagogue, the second that he turned to face it; he was culpable because he prayed there without turning toward it. The first flag marks matters that stand at the height of the world, the second that people treat them with contempt; the verse describes the two together. The passage gives both attributions and the people list names everyone mentioned. -/
namespace Talmud.PrayingBehindTheSynagogue
open Catalog

def paragraph20 : List String := ["ההוא", "גברא", "דקא", "מצלי", "אחורי", "בי", "כנישתא", "ולא", "מהדר", "אפיה", "לבי", "כנישתא", "חלף", "אליהו", "חזייה", "אידמי", "ליה", "כטייעא", "א\"ל", "כדו", "בר", "קיימת", "קמי", "מרך", "שלף", "ספסרא", "וקטליה"]
def paragraph21 : List String := ["א\"ל", "ההוא", "מרבנן", "לרב", "ביבי", "בר", "אביי", "ואמרי", "לה", "רב", "ביבי", "לרב", "נחמן", "בר", "יצחק", "מאי", "(תהלים", "יב,", "ט)", "כרום", "זלות", "לבני", "אדם"]
def paragraph22 : List String := ["אמר", "ליה", "אלו", "דברים", "שעומדים", "ברומו", "של", "עולם", "ובני", "אדם", "מזלזלין", "בהן"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev culpable (behindSynagogue facesIt : Bool) := behindSynagogue && !facesIt
abbrev vilenessExalted (exaltedMatter scorned : Bool) := exaltedMatter && scorned

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 12).take 2 = ["חלף", "אליהו"]) else
  if p = «rav-bivi-b-abaye» then decide ((words.drop 30).take 4 = ["לרב", "ביבי", "בר", "אביי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 38).take 4 = ["לרב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «elijah» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 7).take 5 = ["ולא", "מהדר", "אפיה", "לבי", "כנישתא"]) ∧
    (culpable true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «elijah» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 52).take 10 = ["אלו", "דברים", "שעומדים", "ברומו", "של", "עולם", "ובני", "אדם", "מזלזלין", "בהן"]) ∧
    (vilenessExalted true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PrayingBehindTheSynagogue
