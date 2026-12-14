import VerifiedTalmud.Catalog
/-! 111a:11–12. Whether he could go down from the Land of Israel to perform levirate marriage. The first flag is leaving the Land; the second marrying a Samaritan. Rabbi Ḥanina is taken to be Rabbi Ḥanina bar Ḥama. His brother married a Samaritan and died, blessed be God who killed him, and he would follow him down? Leaving the Land is condemned even for a mitzva. -/
namespace Talmud.BrotherWhoMarriedASamaritan
open Catalog

def paragraph11 : List String := ["ההוא", "גברא", "דנפלה", "ליה", "יבמה", "בי", "חוזאה", "אתא", "לקמיה", "דר'", "חנינא", "א\"ל", "מהו", "למיחת", "וליבמה"]
def paragraph12 : List String := ["א\"ל", "אחיו", "נשא", "כותית", "ומת", "ברוך", "המקום", "שהרגו", "והוא", "ירד", "אחריו"]

def words : List String := paragraph11 ++ paragraph12
abbrev condemned (leftTheLand marriedSamaritan : Bool) := leftTheLand || marriedSamaritan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 8).take 3 = ["לקמיה", "דר'", "חנינא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 12).take 3 = ["מהו", "למיחת", "וליבמה"]) ∧
    (condemned true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 20).take 6 = ["ברוך", "המקום", "שהרגו", "והוא", "ירד", "אחריו"]) ∧
    (condemned l true = true ∧ condemned false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BrotherWhoMarriedASamaritan
