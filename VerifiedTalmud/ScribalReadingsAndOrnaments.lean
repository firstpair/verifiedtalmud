import VerifiedTalmud.Catalog
/-! 37b:7–8. The list holds the words the Gemara gives: eretz, shamayim, mitzrayim, which are vocalized differently at a pause. The second list holds the five verses cited: after you pass on, after she shall go, after she shall be brought in, the singers after, and your righteousness like the mighty mountains. With the three vocalizations they make eight examples. -/
namespace Talmud.ScribalReadingsAndOrnaments
open Catalog

def paragraph7 : List String := ["מקרא", "סופרים", "אָרֶץ", "שָׁמַיִם", "מִצְרַיִם"]
def paragraph8 : List String := ["עיטור", "סופרים", "אחר", "תעבורו", "(בראשית", "יח,", "ה)", "אחר", "תלכו", "(בראשית", "כד,", "נה)", "אחר", "תאסף", "(במדבר", "יב,", "יד)", "קדמו", "שרים", "אחר", "נוגנים", "(תהלים", "סח,", "כו)", "צדקתך", "כהררי", "אל", "(תהלים", "לו,", "ז)"]

def words : List String := paragraph7 ++ paragraph8
abbrev mikraSoferim : List String := ["eretz", "shamayim", "mitzrayim"]
abbrev itturSoferim : List String := ["achar taavoru", "achar telechu", "achar teasef", "achar nogenim", "kehararei el"]
abbrev both (a b : List String) : Nat := a.length + b.length

theorem textualCase  :
    ((words.drop 0).take 5 = ["מקרא", "סופרים", "אָרֶץ", "שָׁמַיִם", "מִצְרַיִם"]) ∧
    (mikraSoferim.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 4 = ["קדמו", "שרים", "אחר", "נוגנים"]) ∧
    (itturSoferim.length = 5 ∧ both mikraSoferim itturSoferim = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScribalReadingsAndOrnaments
