import VerifiedTalmud.Catalog
/-! 52a:2–3. Rav Huna says the mitzva is that the yavam first betroths her and then has intercourse; the flags mark the prior betrothal and the intercourse. One might think that since levirate betrothal removes the levirate bond and brings in the bond of betrothal, he did not do a mitzva; the mishna teaches otherwise. The flags mark that the betrothal removes the bond and that the mishna taught the case. -/
namespace Talmud.BetrothalThenIntercourseForTheYevama
open Catalog

def paragraph2 : List String := ["עשה", "מאמר", "ובעל", "הרי", "זו", "כמצותה:", "לימא", "מסייע", "ליה", "לרב", "הונא", "דאמר", "רב", "הונא", "מצות", "יבמה", "מקדש", "ואח\"כ", "בועל", "אימא", "אף", "זה", "כמצותה"]
def paragraph3 : List String := ["פשיטא", "סד\"א", "כיון", "דאמר", "מר", "העושה", "מאמר", "ביבמתו", "פרחה", "הימנו", "זיקת", "יבמין", "וחלה", "עליו", "זיקת", "ארוסין", "ונשואין", "אימא", "לאו", "מצוה", "קעביד", "קמ\"ל"]

def words : List String := paragraph2 ++ paragraph3
abbrev asMitzva (betrothedFirst thenIntercourse : Bool) : Bool := betrothedFirst && thenIntercourse
abbrev wouldThink (removesBond taught : Bool) : Bool := removesBond && !taught

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 11).take 3 = ["דאמר", "רב", "הונא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 14).take 3 = ["מצות", "יבמה", "מקדש"]) ∧
    (asMitzva true true = true ∧ asMitzva false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 40).take 4 = ["אימא", "לאו", "מצוה", "קעביד"]) ∧
    (wouldThink true false = true ∧ wouldThink r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BetrothalThenIntercourseForTheYevama
