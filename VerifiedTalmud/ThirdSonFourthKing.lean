import VerifiedTalmud.Catalog
/-! 5b:13–14. Use the reported succession and count only Josiah’s sons in the filtered list. Indices start at zero. Treat Shallum and Mattaniah as alternative designations of the final king. Count occurrences of any of the three names in the succession. -/
namespace Talmud.ThirdSonFourthKing
open Catalog

def paragraph13 : List String := ["אמר", "מר", "הוא", "שלום", "הוא", "צדקיה", "והא", "בדרי", "קחשיב", "ומאי", "קרי", "ליה", "שלישי", "שהוא", "שלישי", "לבנים", "ומאי", "קרי", "ליה", "רביעי", "שהוא", "רביעי", "למלכות", "משום", "דמלך", "יכניה", "קמיה", "בתחלה", "מלך", "יהואחז", "וסוף", "מלך", "יהויקים", "וסוף", "מלך", "יכניה", "וסוף", "מלך", "צדקיה"]
def paragraph14 : List String := ["ת\"ר", "הוא", "שלום", "הוא", "צדקיה", "ולמה", "נקרא", "שמו", "שלום", "שהיה", "שלם", "במעשיו", "דבר", "אחר", "שלום", "ששלם", "מלכות", "בית", "דוד", "בימיו", "ומה", "שמו", "מתניה", "שמו", "שנאמר", "(מלכים", "ב", "כד,", "יז)", "וימלך", "את", "מתניה", "דודו", "תחתיו", "ויסב", "שמו", "צדקיה"]

def words : List String := paragraph13 ++ paragraph14
abbrev kings := ["יהואחז","יהויקים","יכניה","צדקיה"]
abbrev sonsInSuccession := kings.filter (fun k => k != "יכניה")

def inPassage (p : Person) : Bool :=
  if p = «zedekiah» then decide ((words.drop 5).take 1 = ["צדקיה"]) else
  if p = «jehoahaz-of-judah» then decide ((words.drop 29).take 1 = ["יהואחז"]) else
  if p = «jehoiakim» then decide ((words.drop 32).take 1 = ["יהויקים"]) else
  if p = «jehoiachin» then decide ((words.drop 25).take 1 = ["יכניה"]) else
  false

theorem textualCase  :
    (inPassage «zedekiah» = true ∧
     inPassage «jehoahaz-of-judah» = true ∧
     inPassage «jehoiakim» = true ∧
     inPassage «jehoiachin» = true ∧
     (words.drop 13).take 14 = ["שהוא", "שלישי", "לבנים", "ומאי", "קרי", "ליה", "רביעי", "שהוא", "רביעי", "למלכות", "משום", "דמלך", "יכניה", "קמיה"] ∧
     (words.drop 27).take 12 = ["בתחלה", "מלך", "יהואחז", "וסוף", "מלך", "יהויקים", "וסוף", "מלך", "יכניה", "וסוף", "מלך", "צדקיה"]) ∧
    (kings[3]? = some "צדקיה" ∧ sonsInSuccession[2]? = some "צדקיה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «zedekiah» = true ∧
     inPassage «jehoahaz-of-judah» = true ∧
     inPassage «jehoiakim» = true ∧
     inPassage «jehoiachin» = true ∧
     (words.drop 2).take 4 = ["הוא", "שלום", "הוא", "צדקיה"] ∧
     (words.drop 59).take 4 = ["ומה", "שמו", "מתניה", "שמו"] ∧
     (words.drop 73).take 3 = ["ויסב", "שמו", "צדקיה"]) ∧
    (kings.filter (fun k => ["שלום","מתניה","צדקיה"].contains k) = ["צדקיה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirdSonFourthKing
