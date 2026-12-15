import VerifiedTalmud.Catalog
/-! 18b:4–5. The first flag marks designation that effects marriage, the second that the master spread his garment over her. Had designation effected marriage the father would keep no authority to designate her again; since the baraita lets him, designation effects only betrothal. The first flag marks a daughter betrothed to a man obligated to provide food, clothing and conjugal rights, the second a sale as a maidservant. He reads the baraita as ordinary betrothal: once given to such a man she can no longer be sold. -/
namespace Talmud.DesignationIsBetrothal
open Catalog

def paragraph4 : List String := ["תא", "שמע", "בבגדו", "בה", "כיון", "שפירש", "טליתו", "עליה", "שוב", "אינו", "רשאי", "למוכרה", "זבוני", "הוא", "דלא", "מזבין", "לה", "הא", "יעודי", "מייעד", "לה", "ואי", "אמרת", "נישואין", "עושה", "כיון", "דנישאת", "שוב", "אין", "לאביה", "רשות", "בה", "אלא", "לאו", "שמע", "מינה", "אירוסין", "עושה"]
def paragraph5 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "הכא", "בקידושין", "דעלמא", "קאי", "וה\"ק", "כיון", "שמסרה", "אביה", "למי", "שנתחייב", "בשארה", "כסותה", "ועונתה", "שוב", "אין", "יכול", "למוכרה"]

def words : List String := paragraph4 ++ paragraph5
abbrev canDesignateAgain (designationMarries garmentSpread : Bool) : Bool := !(designationMarries && garmentSpread)
abbrev maySell (betrothedToObligated maidservantSale : Bool) : Bool := !betrothedToObligated

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 38).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 27).take 5 = ["שוב", "אין", "לאביה", "רשות", "בה"]) ∧
    (canDesignateAgain m true = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 43).take 4 = ["הכא", "בקידושין", "דעלמא", "קאי"]) ∧
    (maySell true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DesignationIsBetrothal
