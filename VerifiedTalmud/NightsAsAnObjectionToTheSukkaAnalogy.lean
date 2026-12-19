import VerifiedTalmud.Catalog
/-! 131b:10. The discussion concerns Rabbi Eliezer’s view about preparations on Shabbat. Model the proposed direct comparison as requiring a shared basis and no distinguishing stringency in the source. Sukka applies by night as by day. The earlier argument used a specific seven-day verbal link. Model that special warrant separately from the rejected ordinary inference in the reverse direction. -/
namespace Talmud.NightsAsAnObjectionToTheSukkaAnalogy
open Catalog

def words : List String := ["וליכתוב", "רחמנא", "בסוכה", "וניתי", "הנך", "וניגמור", "מיניה", "משום", "דאיכא", "למיפרך", "מה", "לסוכה", "שכן", "נוהגת", "בלילות", "כבימים:"]

def context131bp8 : List String := ["סוכה", "וכל", "מכשיריה", "דוחין", "את", "השבת", "דברי", "רבי", "אליעזר", "מנא", "ליה", "לר\"א", "הא", "אי", "מעומר", "ושתי", "הלחם", "שכן", "צורך", "גבוה", "הוא", "אי", "מלולב", "שכן", "טעון", "ארבעה", "מינים"]
def context131bp9 : List String := ["אלא", "גמר", "שבעת", "ימים", "מלולב", "מה", "להלן", "מכשיריו", "דוחין", "את", "השבת", "אף", "כאן", "נמי", "מכשיריו", "דוחין", "את", "השבת"]
def transfers (shared special explicitLink : Bool) := shared && (!special || explicitLink)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context131bp8.drop 7).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (shared nights : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 7 = ["וליכתוב", "רחמנא", "בסוכה", "וניתי", "הנך", "וניגמור", "מיניה"]) ∧
    (transfers shared nights false = true ↔ shared = true ∧ nights = false) := by
  refine ⟨by decide, ?_⟩
  cases shared <;> cases nights <;> decide

theorem consequence (shared nights : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 6 = ["מה", "לסוכה", "שכן", "נוהגת", "בלילות", "כבימים:"]) ∧
    (((context131bp9.drop 1).take 4 = ["גמר", "שבעת", "ימים", "מלולב"]) ∧ (transfers shared nights true ≠ transfers shared nights false ↔ shared = true ∧ nights = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases shared <;> cases nights <;> decide

end Talmud.NightsAsAnObjectionToTheSukkaAnalogy
