import VerifiedTalmud.Catalog
/-! 49a:4–6. The first flag says covenant and Torah are mentioned in the blessing of the land, the second that David’s kingdom is mentioned in the blessing for Jerusalem. Rabbi Yaakov bar Aḥa, citing Rav, says one who omits these has not fulfilled his obligation. Rabbi Il’a, who reports him, is not linked: the catalog has no entry with this Babylonian spelling. He concludes with “Savior of Israel”; the Gemara reads him as adding it to “Builder of Jerusalem”, not replacing it. -/
namespace Talmud.CovenantTorahAndDavidsKingdomInGrace
open Catalog

def paragraph4 : List String := ["מסייע", "ליה", "לר'", "אילעא", "דא\"ר", "אילעא", "א\"ר", "יעקב", "בר", "אחא", "משום", "רבינו", "כל", "שלא", "אמר", "ברית", "ותורה", "בברכת", "הארץ", "ומלכות", "בית", "דוד", "בבונה", "ירושלים", "לא", "יצא", "ידי", "חובתו"]
def paragraph5 : List String := ["פליגי", "בה", "אבא", "יוסי", "בן", "דוסתאי", "ורבנן", "חד", "אמר", "הטוב", "והמטיב", "צריכה", "מלכות", "וחד", "אמר", "אינה", "צריכה", "מלכות", "מאן", "דאמר", "צריכה", "מלכות", "קסבר", "דרבנן", "ומאן", "דאמר", "אינה", "צריכה", "מלכות", "קסבר", "דאורייתא:"]
def paragraph6 : List String := ["ת\"ר", "מהו", "חותם", "בבנין", "ירושלים", "רבי", "יוסי", "בר'", "יהודה", "אומר", "מושיע", "ישראל", "מושיע", "ישראל", "אין", "בנין", "ירושלים", "לא", "אלא", "אימא", "אף", "מושיע", "ישראל."]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev fulfilled (covenantTorah davidsKingdom : Bool) : Bool := covenantTorah && davidsKingdom
abbrev closings (yoseView : Bool) : List String := if yoseView then ["בונה ירושלים", "מושיע ישראל"] else ["בונה ירושלים"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 7).take 3 = ["יעקב", "בר", "אחא"]) else
  if p = «abba-yose-b-dostai» then decide ((words.drop 30).take 4 = ["אבא", "יוסי", "בן", "דוסתאי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 64).take 4 = ["רבי", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «abba-yose-b-dostai» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 12).take 7 = ["כל", "שלא", "אמר", "ברית", "ותורה", "בברכת", "הארץ"]) ∧
    (fulfilled false d = false ∧ fulfilled true true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «abba-yose-b-dostai» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 77).take 5 = ["אלא", "אימא", "אף", "מושיע", "ישראל."]) ∧
    ((closings true).length = 2 ∧ closings false = ["בונה ירושלים"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CovenantTorahAndDavidsKingdomInGrace
