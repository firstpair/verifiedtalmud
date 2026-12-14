import VerifiedTalmud.Catalog
/-! 57a:7–8. Count the crossbreed, the look-alike, the one born by caesarean section, the one too young and the orphan as one each. The five carried over from offerings are joined by the animal with a fatal defect, excluded by the tithe’s own verse. -/
namespace Talmud.ExclusionsFromTheTithePen
open Catalog

def paragraph7 : List String := ["גמ׳", "מנא", "ה\"מ", "דת\"ר", "(ויקרא", "כב,", "כז)", "שור", "או", "כשב", "פרט", "לכלאים", "או", "עז", "פרט", "לנדמה", "כי", "יולד", "פרט", "ליוצא", "דופן", "והיה", "שבעת", "ימים", "פרט", "למחוסר", "זמן", "תחת", "אמו", "פרט", "ליתום"]
def paragraph8 : List String := ["רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "אומר", "נאמר", "כאן", "(ויקרא", "כז,", "לב)", "תחת", "השבט", "ונאמר", "להלן", "תחת", "אמו", "מה", "להלן", "פרט", "לכל", "השמות", "הללו", "אף", "כאן", "פרט", "לכל", "השמות", "הללו", "ומה", "כאן", "פרט", "לטרפה", "אף", "להלן", "פרט", "לטרפה"]

def words : List String := paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 31).take 8 = ["רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה"]) else
  false

theorem textualCase (a b c d e : Nat) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 27).take 4 = ["תחת", "אמו", "פרט", "ליתום"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → a + b + c + d + e = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 51).take 12 = ["מה", "להלן", "פרט", "לכל", "השמות", "הללו", "אף", "כאן", "פרט", "לכל", "השמות", "הללו"]) ∧
    (n = 5 → n + 1 = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ExclusionsFromTheTithePen
