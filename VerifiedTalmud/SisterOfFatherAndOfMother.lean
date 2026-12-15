import VerifiedTalmud.Catalog
/-! 15a:13–14. The verse “he has uncovered his sister’s nakedness” makes him liable separately as sister, father’s sister and mother’s sister: three offerings. A wicked man fathered two daughters with his mother, then a son with one of them; that son with the other daughter has a woman who is his sister, his father’s sister and his mother’s sister. The attribution (Rav Adda bar Ahava) is left unnamed: the catalog has two identical entries for him. -/
namespace Talmud.SisterOfFatherAndOfMother
open Catalog

def paragraph13 : List String := ["אלא", "אמר", "קרא", "(ויקרא", "כ,", "יז)", "ערות", "אחותו", "גלה", "לחייב", "על", "אחותו", "שהיא", "אחות", "אביו", "שהיא", "אחות", "אמו"]
def paragraph14 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "משכחת", "לה", "ברשיעא", "בר", "רשיעא", "שבא", "על", "אמו", "והוליד", "ב'", "בנות", "וחזר", "ובא", "על", "אחת", "מהן", "והוליד", "בן", "ובא", "בנו", "על", "אחות", "אמו", "שהיא", "אחותו", "שהיא", "אחות", "אביו", "דהוה", "ליה", "רשיעא", "בר", "רשיעא"]

def words : List String := paragraph13 ++ paragraph14
abbrev offerings (sister fathersSister mothersSister : Bool) : Nat := (if sister then 1 else 0) + (if fathersSister then 1 else 0) + (if mothersSister then 1 else 0)
abbrev daughters : Nat := 2

theorem textualCase  :
    ((words.drop 6).take 12 = ["ערות", "אחותו", "גלה", "לחייב", "על", "אחותו", "שהיא", "אחות", "אביו", "שהיא", "אחות", "אמו"]) ∧
    (offerings true true true = 3 ∧ offerings true false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 28).take 6 = ["שבא", "על", "אמו", "והוליד", "ב'", "בנות"]) ∧
    (daughters + n = 2 + n) := by
  refine ⟨by decide, ?_⟩
  unfold daughters
  omega

end Talmud.SisterOfFatherAndOfMother
