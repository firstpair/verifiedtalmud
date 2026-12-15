import VerifiedTalmud.Catalog
/-! 72a:14–17. First flag: the burglar entered under conditions where he may be killed; second: the ruling of Rav, that such a burglar acquires what he took. Rava would not take back what the burglars now owned under that ruling. First flag: it is clear he is hostile; second: it is clear he comes in peace; third: the first baraita’s reading. In the uncertain case the first baraita forbids killing and the second permits it, the contradiction the Gemara answers in 72a:17. -/
namespace Talmud.RamsReturnedByTheBurglars
open Catalog

def paragraph14 : List String := ["רבא", "איגנבו", "ליה", "דיכרי", "במחתרתא", "אהדרינהו", "ניהליה", "ולא", "קבלינהו", "אמר", "הואיל", "ונפק", "מפומיה", "דרב"]
def paragraph15 : List String := ["ת\"ר", "(שמות", "כב,", "א)", "אין", "לו", "דמים", "אם", "זרחה", "השמש", "עליו", "וכי", "השמש", "עליו", "בלבד", "זרחה", "אלא", "אם", "ברור", "לך", "הדבר", "כשמש", "שאין", "לו", "שלום", "עמך", "הרגהו", "ואם", "לאו", "אל", "תהרגהו"]
def paragraph16 : List String := ["תניא", "אידך", "אם", "זרחה", "השמש", "עליו", "דמים", "לו", "וכי", "השמש", "עליו", "בלבד", "זרחה", "אלא", "אם", "ברור", "לך", "כשמש", "שיש", "לו", "שלום", "עמך", "אל", "תהרגהו", "ואם", "לאו", "הרגהו", "קשיא", "סתמא", "אסתמא"]
def paragraph17 : List String := ["לא", "קשיא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev thiefOwns (mayBeKilled ravRuling : Bool) : Bool := mayBeKilled && ravRuling
abbrev mayKill (clearHostile clearPeaceful firstBaraita : Bool) : Bool := if firstBaraita then clearHostile else !clearPeaceful

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rav» then decide ((words.drop 13).take 1 = ["דרב"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 4 = ["הואיל", "ונפק", "מפומיה", "דרב"]) ∧
    (thiefOwns true true = true ∧ thiefOwns false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 30).take 11 = ["אלא", "אם", "ברור", "לך", "הדבר", "כשמש", "שאין", "לו", "שלום", "עמך", "הרגהו"]) ∧
    (mayKill false false true = false ∧ mayKill false false false = true ∧ mayKill true false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RamsReturnedByTheBurglars
