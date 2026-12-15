import VerifiedTalmud.Catalog
/-! 59b:15. The first flag marks a flaw the speaker shares, the second remarking on it to another. Do not reproach another with a blemish you have yourself, as Israel too were strangers. One whose family has a hanged man should not say to another “hang up the fish”; with a shared flaw any such remark is forbidden. -/
namespace Talmud.BlemishYouShareDoNotMention
open Catalog

def words : List String := ["מאי", "דכתיב", "וגר", "לא", "תונה", "ולא", "תלחצנו", "כי", "גרים", "הייתם", "בארץ", "מצרים", "(תנינא)", "רבי", "נתן", "אומר", "מום", "שבך", "אל", "תאמר", "לחברך", "והיינו", "דאמרי", "אינשי", "דזקיף", "ליה", "זקיפא", "בדיותקיה", "לא", "נימא", "ליה", "לחבריה", "זקיף", "ביניתא:"]

abbrev forbiddenRemark (flawYouShare remarkOnOther : Bool) : Bool := flawYouShare && remarkOnOther

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 14).take 1 = ["נתן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 13).take 8 = ["רבי", "נתן", "אומר", "מום", "שבך", "אל", "תאמר", "לחברך"]) ∧
    (forbiddenRemark true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 24).take 10 = ["דזקיף", "ליה", "זקיפא", "בדיותקיה", "לא", "נימא", "ליה", "לחבריה", "זקיף", "ביניתא:"]) ∧
    (forbiddenRemark s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BlemishYouShareDoNotMention
