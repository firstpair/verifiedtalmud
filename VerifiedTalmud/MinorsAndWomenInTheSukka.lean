import VerifiedTalmud.Catalog
/-! 28a:9–10. The first flag marks a child who still needs his mother; the second marks the stricter practice shown by Shammai the Elder for his newborn grandson. The flag marks a woman. -/
namespace Talmud.MinorsAndWomenInTheSukka
open Catalog

def paragraph9 : List String := ["נשים", "ועבדים", "וקטנים", "פטורין", "מן", "הסוכה", "קטן", "שאינו", "צריך", "לאמו", "חייב", "בסוכה", "מעשה", "וילדה", "כלתו", "של", "שמאי", "הזקן", "ופיחת", "את", "המעזיבה", "וסיכך", "על", "גבי", "המטה", "בשביל", "קטן:"]
def paragraph10 : List String := ["גמ׳", "מה\"מ", "דת\"ר", "אזרח", "זה", "אזרח", "(ויקרא", "כג,", "מב)", "האזרח", "להוציא", "את", "הנשים", "כל", "לרבות", "את", "הקטנים"]

def words : List String := paragraph9 ++ paragraph10
abbrev minorObligated (needsMother strict : Bool) := strict || !needsMother
abbrev fromVerse (woman : Bool) := !woman

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 16).take 2 = ["שמאי", "הזקן"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «shammai» = true ∧
     (words.drop 6).take 6 = ["קטן", "שאינו", "צריך", "לאמו", "חייב", "בסוכה"] ∧
     (words.drop 21).take 6 = ["וסיכך", "על", "גבי", "המטה", "בשביל", "קטן:"]) ∧
    ((minorObligated n false = true ↔ n = false) ∧ minorObligated n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (w : Bool) :
    (inPassage «shammai» = true ∧
     (words.drop 36).take 8 = ["האזרח", "להוציא", "את", "הנשים", "כל", "לרבות", "את", "הקטנים"]) ∧
    (fromVerse w = false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MinorsAndWomenInTheSukka
