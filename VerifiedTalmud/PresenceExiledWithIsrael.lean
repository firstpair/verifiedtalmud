import VerifiedTalmud.Catalog
/-! 29a:4. He names two exiles with a verse for each: Egypt (“when they were in Egypt”) and Babylonia (“for your sake I have sent to Babylonia”); one each makes two. ר"ש בן יוחי is Rabbi Shimon ben Yoḥai, spelled out by the patronymic. The first flag marks that the verse says “He will return” (ושב) rather than “He will bring back” (והשיב), the second that the Presence went into the exiles with them; with both, God returns together with them. -/
namespace Talmud.PresenceExiledWithIsrael
open Catalog

def words : List String := ["תניא", "ר\"ש", "בן", "יוחי", "אומר", "בוא", "וראה", "כמה", "חביבין", "ישראל", "לפני", "הקב\"ה", "שבכל", "מקום", "שגלו", "שכינה", "עמהן", "גלו", "למצרים", "שכינה", "עמהן", "שנאמר", "(שמואל", "א", "ב,", "כז)", "הנגלה", "נגליתי", "לבית", "אביך", "בהיותם", "במצרים", "וגו'", "גלו", "לבבל", "שכינה", "עמהן", "שנאמר", "(ישעיהו", "מג,", "יד)", "למענכם", "שלחתי", "בבלה", "ואף", "כשהן", "עתידין", "ליגאל", "שכינה", "עמהן", "שנאמר", "(דברים", "ל,", "ג)", "ושב", "ה'", "אלהיך", "את", "שבותך", "והשיב", "לא", "נאמר", "אלא", "ושב", "מלמד", "שהקב\"ה", "שב", "עמהן", "מבין", "הגליות"]

abbrev exilesWithPresence (egypt babylon : Nat) := egypt + babylon
abbrev returnsWithThem (verbIsReturn presenceInExile : Bool) := verbIsReturn && presenceInExile

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 3 = ["ר\"ש", "בן", "יוחי"]) else
  false

theorem textualCase (e b : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 33).take 4 = ["גלו", "לבבל", "שכינה", "עמהן"]) ∧
    (e = 1 → b = 1 → exilesWithPresence e b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold exilesWithPresence
  omega

theorem consequence (v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 59).take 5 = ["והשיב", "לא", "נאמר", "אלא", "ושב"]) ∧
    (returnsWithThem v true = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.PresenceExiledWithIsrael
