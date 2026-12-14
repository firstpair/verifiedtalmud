import VerifiedTalmud.Catalog
/-! 12b:2–3. The first flag marks pillars on the waters, the second waters on the mountains; Rabbi Yosei chains the two. Rabbi Yosei of the baraita is taken as Rabbi Yosei ben Ḥalafta. The Rabbis say twelve after the tribes, others seven after “her seven pillars”, and Rabbi Elazar ben Shammua one, named the righteous. -/
namespace Talmud.PillarsOfTheEarth
open Catalog

def paragraph2 : List String := ["תניא", "ר'", "יוסי", "אומר", "אוי", "להם", "לבריות", "שרואות", "ואינן", "יודעות", "מה", "רואות", "עומדות", "ואין", "יודעות", "על", "מה", "הן", "עומדות", "הארץ", "על", "מה", "עומדת", "על", "העמודים", "שנאמר", "(איוב", "ט,", "ו)", "המרגיז", "ארץ", "ממקומה", "ועמודיה", "יתפלצון", "עמודים", "על", "המים", "שנאמר", "(תהלים", "קלו,", "ו)", "לרוקע", "הארץ", "על", "המים", "מים", "על", "ההרים", "שנאמר", "על", "הרים", "יעמדו", "מים", "הרים", "ברוח", "שנאמר", "(עמוס", "ד,", "יג)", "כי", "הנה", "יוצר", "הרים", "ובורא", "רוח", "רוח", "בסערה", "שנאמר", "(תהלים", "קמח,", "ח)", "רוח", "סערה", "עושה", "דברו", "סערה", "תלויה", "בזרועו", "של", "הקב\"ה", "שנאמר", "(דברים", "לג,", "כז)", "ומתחת", "זרועות", "עולם"]
def paragraph3 : List String := ["וחכ\"א", "על", "י\"ב", "עמודים", "עומדת", "שנאמר", "(דברים", "לב,", "ח)", "יצב", "גבולות", "עמים", "למספר", "בני", "ישראל", "וי\"א", "ז'", "עמודים", "שנאמר", "(משלי", "ט,", "א)", "חצבה", "עמודיה", "שבעה", "ר\"א", "בן", "שמוע", "אומר", "על", "עמוד", "אחד", "וצדיק", "שמו", "שנאמר", "(משלי", "י,", "כה)", "וצדיק", "יסוד", "עולם"]

def words : List String := paragraph2 ++ paragraph3
abbrev pillars (opinion : Nat) : Nat := if opinion == 0 then 12 else if opinion == 1 then 7 else 1
abbrev standsOn (waters mountains : Bool) := waters && mountains

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 3 = ["ר'", "יוסי", "אומר"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 112).take 3 = ["ר\"א", "בן", "שמוע"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 19).take 6 = ["הארץ", "על", "מה", "עומדת", "על", "העמודים"]) ∧
    (standsOn true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 116).take 5 = ["על", "עמוד", "אחד", "וצדיק", "שמו"]) ∧
    (pillars 0 = 12 ∧ pillars 1 = 7 ∧ pillars 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PillarsOfTheEarth
