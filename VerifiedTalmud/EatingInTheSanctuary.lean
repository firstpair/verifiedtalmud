import VerifiedTalmud.Catalog
/-! 9a:1–2, 9a:3. In the siege case of Rabbi Yehuda ben Beteira, applying the service argument also to eating would permit entering the Sanctuary without an additional verse. Compare this with the answer’s restriction. One normally serves in the presence of one’s master but does not eat there. For these two activities treat a verse as necessary only for the latter. -/
namespace Talmud.EatingInTheSanctuary
open Catalog

def paragraph1 : List String := ["(במדבר", "יח,", "י)", "בקדש", "הקדשים", "תאכלנו"]
def paragraph2 : List String := ["והא", "למה", "לי", "קרא", "לימא", "בחצר", "אהל", "מועד", "יאכלוה", "ולא", "יהא", "טפל", "חמור", "מן", "העיקר"]
def paragraph3 : List String := ["עבודה", "דאדם", "עובד", "במקום", "רבו", "אמרינן", "שלא", "יהא", "טפל", "חמור", "מן", "העיקר", "אכילה", "שאין", "אדם", "אוכל", "במקום", "רבו", "טעמא", "דכתב", "קרא", "הא", "לא", "כתב", "קרא", "לא", "יהא", "טפל", "חמור", "מן", "העיקר", "לא", "אמרי'"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context8bp18 : List String := ["מיתיבי", "ר'", "יהודה", "בן", "בתירא", "אומר", "מנין", "שאם", "הקיפו", "עובדי", "כוכבים", "את", "העזרה", "שהכהנים", "נכנסין", "להיכל", "ואוכלין", "בקדשי", "קדשים", "ושירי", "מנחות", "ת\"ל"]
def mayEnterFor (eating explicitVerse : Bool) := !eating || explicitVerse

theorem objection  :
    ((words.drop 3).take 3 = ["בקדש", "הקדשים", "תאכלנו"] ∧
     (words.drop 15).take 6 = ["ולא", "יהא", "טפל", "חמור", "מן", "העיקר"]) ∧
    (((context8bp18.drop 1).take 5 = ["ר'", "יהודה", "בן", "בתירא", "אומר"] ∧ (context8bp18.drop 13).take 3 = ["שהכהנים", "נכנסין", "להיכל"]) ∧ (mayEnterFor false false = true ∧ mayEnterFor true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem serviceVersusMeal (eat : Bool) :
    ((words.drop 33).take 6 = ["אכילה", "שאין", "אדם", "אוכל", "במקום", "רבו"]) ∧
    (mayEnterFor eat true ≠ mayEnterFor eat false ↔ eat = true) := by
  refine ⟨by decide, ?_⟩
  cases eat <;> decide

end Talmud.EatingInTheSanctuary
