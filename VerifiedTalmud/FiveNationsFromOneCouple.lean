import VerifiedTalmud.Catalog
/-! 99a:5–6. Rabbi Meir (ר״מ) says a man and a woman can bear children of five nations: convert, gentile, slave, mamzer and Israelite. At first one child converts (convert and gentile, two); immersion as slaves adds a slave (three); the slave’s union with the freed maidservant adds a mamzer (four); freeing both and marrying them adds an Israelite (five). The step counts the events after the first conversion. -/
namespace Talmud.FiveNationsFromOneCouple
open Catalog

def paragraph5 : List String := ["תניא", "היה", "ר\"מ", "אומר", "איש", "ואשה", "פעמים", "שמולידין", "חמש", "אומות"]
def paragraph6 : List String := ["כיצד", "ישראל", "שלקח", "עבד", "ושפחה", "מן", "השוק", "ולהן", "שני", "בנים", "ונתגייר", "אחד", "מהן", "נמצא", "אחד", "גר", "ואחד", "עובד", "כוכבים", "הטבילן", "לשם", "עבדות", "ונזקקו", "זה", "לזה", "הרי", "כאן", "גר", "ועובד", "כוכבים", "ועבד", "שחרר", "את", "השפחה", "ובא", "עליה", "העבד", "הרי", "כאן", "גר", "ועובד", "כוכבים", "ועבד", "וממזר", "שחרר", "שניהם", "והשיאן", "זה", "לזה", "הרי", "כאן", "גר", "ועובד", "כוכבים", "ועבד", "וממזר", "וישראל"]

def words : List String := paragraph5 ++ paragraph6
abbrev nations : List String := ["convert","gentile","slave","mamzer","Israelite"]
abbrev categoriesAfter (step : Nat) : Nat := min 5 (step + 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 4 = ["פעמים", "שמולידין", "חמש", "אומות"]) ∧
    (nations.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 59).take 8 = ["הרי", "כאן", "גר", "ועובד", "כוכבים", "ועבד", "וממזר", "וישראל"]) ∧
    (categoriesAfter 0 = 2 ∧ categoriesAfter 1 = 3 ∧ categoriesAfter 3 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveNationsFromOneCouple
