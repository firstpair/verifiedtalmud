import VerifiedTalmud.Catalog
/-! 8b:13–15. Count cutting meat on the table, kissing on the hand and taking counsel in the field as one each. The speaker of this teaching appears only as an abbreviation and is not named. Three for the Medes and three for the Persians, the latter in Rabban Gamliel’s name. -/
namespace Talmud.ThreeAndThreePraises
open Catalog

def paragraph13 : List String := ["תניא", "אמר", "ר\"ע", "בשלשה", "דברים", "אוהב", "אני", "את", "המדיים", "כשחותכין", "את", "הבשר", "אין", "חותכין", "אלא", "על", "גבי", "השולחן", "כשנושקין", "אין", "נושקין", "אלא", "על", "גב", "היד", "וכשיועצין", "אין", "יועצין", "אלא", "בשדה"]
def paragraph14 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "מאי", "קראה", "(בראשית", "לא)", "וישלח", "יעקב", "ויקרא", "לרחל", "וללאה", "השדה", "אל", "צאנו:"]
def paragraph15 : List String := ["תניא", "אמר", "רבן", "גמליאל", "בשלשה", "דברים", "אוהב", "אני", "את", "הפרסיים", "הן", "צנועין", "באכילתן", "וצנועין", "בבית", "הכסא", "וצנועין", "בדבר", "אחר:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15


def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 49).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 3).take 6 = ["בשלשה", "דברים", "אוהב", "אני", "את", "המדיים"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m p : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 51).take 6 = ["בשלשה", "דברים", "אוהב", "אני", "את", "הפרסיים"]) ∧
    (m = 3 → p = 3 → m + p = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeAndThreePraises
