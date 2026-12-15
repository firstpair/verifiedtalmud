import VerifiedTalmud.Catalog
/-! 13a:13–14. First flag: a youth was burned by the electrum; second: Ḥananya ben Ḥizkiya’s argument that the youth was exceptional. Ḥananya ben Ḥizkiya is taken as hananyah-b-hizkiyah-b-garon. The same flags. Since the book was not suppressed, the electrum is still expounded; without harm there was never ground to suppress it. -/
namespace Talmud.YouthWhoComprehendedTheElectrum
open Catalog

def paragraph13 : List String := ["ת\"ר", "מעשה", "בתינוק", "אחד", "שהיה", "קורא", "בבית", "רבו", "בספר", "יחזקאל", "והיה", "מבין", "בחשמל", "ויצאה", "אש", "מחשמל", "ושרפתו", "וביקשו", "לגנוז", "ספר", "יחזקאל", "אמר", "להם", "חנניה", "בן", "חזקיה", "אם", "זה", "חכם", "הכל", "חכמים", "הן"]
def paragraph14 : List String := ["מאי", "חשמל", "אמר", "רב", "יהודה"]

def words : List String := paragraph13 ++ paragraph14
abbrev suppressBook (harmedOne hananyaView : Bool) : Bool := harmedOne && !hananyaView

def inPassage (p : Person) : Bool :=
  if p = «hananyah-b-hizkiyah-b-garon» then decide ((words.drop 23).take 1 = ["חנניה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 36).take 1 = ["יהודה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «hananyah-b-hizkiyah-b-garon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 26).take 6 = ["אם", "זה", "חכם", "הכל", "חכמים", "הן"]) ∧
    (suppressBook true false = true ∧ suppressBook true true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «hananyah-b-hizkiyah-b-garon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 32).take 2 = ["מאי", "חשמל"]) ∧
    (suppressBook false h = false ∧ suppressBook true h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.YouthWhoComprehendedTheElectrum
