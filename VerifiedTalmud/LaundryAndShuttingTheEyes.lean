import VerifiedTalmud.Catalog
/-! 57b:6–7. Rabbi Yoḥanan in the name of Rabbi Bana’a: partners may prevent each other from any use of the courtyard except laundry, since Jewish women should not be shamed over laundry. The first flag marks partners, the second laundry. Rabbi Ḥiyya bar Abba: one who does not look at women while they stand at their laundry. The first flag marks looking, the second the laundry. -/
namespace Talmud.LaundryAndShuttingTheEyes
open Catalog

def paragraph6 : List String := ["א\"ר", "יוחנן", "משום", "ר'", "בנאה", "בכל", "שותפין", "מעכבין", "זה", "את", "זה", "חוץ", "מן", "הכביסה", "שאין", "דרכן", "של", "בנות", "ישראל", "להתבזות", "על", "הכביסה"]
def paragraph7 : List String := ["(ישעיהו", "לג,", "טו)", "ועוצם", "עיניו", "מראות", "ברע", "א\"ר", "חייא", "בר", "אבא", "זה", "שאין", "מסתכל", "בנשים", "בשעה", "שעומדות", "על", "הכביסה"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayPrevent (partners laundry : Bool) : Bool := partners && !laundry
abbrev praised (looks atLaundry : Bool) : Bool := !(looks && atLaundry)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rabbi-bannaah» then decide ((words.drop 3).take 2 = ["ר'", "בנאה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 30).take 3 = ["חייא", "בר", "אבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-bannaah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 5).take 9 = ["בכל", "שותפין", "מעכבין", "זה", "את", "זה", "חוץ", "מן", "הכביסה"]) ∧
    (mayPrevent p true = false ∧ mayPrevent true false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-bannaah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 33).take 8 = ["זה", "שאין", "מסתכל", "בנשים", "בשעה", "שעומדות", "על", "הכביסה"]) ∧
    (praised true true = false ∧ praised false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LaundryAndShuttingTheEyes
