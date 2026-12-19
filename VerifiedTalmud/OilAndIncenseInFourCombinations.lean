import VerifiedTalmud.Catalog
/-! 59a:1–3, 59a:4–5, 59a:7–8, 59a:9–10, 59a:11, 59a:12–15, 59a:16–18, 59a:19–21, 59a:22–24, 59a:25–26, 59a:27–29. Group all entries of this first list together. For the loaves and wafers distinguish Rav Pappa’s reading of ten of one form from Rabbi Shimon’s mixed example. Order each pair as oil and frankincense. The accompanying offering and the showbread have opposite requirements. The two loaves and the sinner’s and jealousy offerings need neither. Use the restriction on oil to exhibit the counterexample to the proposed inference from the accompanying offering. The second restriction prevents transferring the requirement of frankincense from showbread by the same reasoning. Track only the incense requirement for the inauguration offering of the eighth day, and both exclusions for the two loaves. Expand the mnemonic as measures, consecration in a vessel, location, change of form, presentation and altar fire. Six traits on either side leave the comparison level. Give the express inclusion of an individual’s offering by nefesh priority in this argument. Treat bringing an offering on its own account as one trait in addition to the tenth, mixing, log of oil and presentation. The four opposing traits are communal obligation counted as two traits, impurity and Sabbath. The answer again invokes the individual. With no automatic inference from a permanent rule to this special occasion, exclusion would leave the default unchanged. An explicit inclusion changes it. Continue the counterargument onto the next side. Count the eleven stated traits even though the response invokes nefesh to retain both requirements for a priest’s offering. -/
namespace Talmud.OilAndIncenseInFourCombinations
open Catalog

def paragraph1 : List String := ["מתני׳", "יש", "טעונות", "שמן", "ולבונה", "שמן", "ולא", "לבונה", "לבונה", "ולא", "שמן", "לא", "לבונה", "ולא", "שמן"]
def paragraph2 : List String := ["ואלו", "טעונות", "שמן", "ולבונה", "מנחת", "הסולת", "והמחבת", "והמרחשת", "והחלות", "והרקיקין"]
def paragraph3 : List String := ["מנחת", "כהנים", "מנחת", "כהן", "משיח", "מנחת", "עובד", "כוכבים", "מנחת", "נשים", "מנחת", "העומר"]
def paragraph4 : List String := ["מנחת", "נסכים", "טעונה", "שמן", "ואין", "טעונה", "לבונה", "לחם", "הפנים", "טעון", "לבונה", "ואין", "טעון", "שמן"]
def paragraph5 : List String := ["שתי", "הלחם", "ומנחת", "חוטא", "ומנחת", "קנאות", "אין", "טעונין", "לא", "שמן", "ולא", "לבונה:"]
def paragraph7 : List String := ["תנו", "רבנן", "(ויקרא", "ב,", "טו)", "ונתת", "עליה", "שמן", "ולא", "על", "לחם", "הפנים", "שמן"]
def paragraph8 : List String := ["שיכול", "והלא", "דין", "הוא", "ומה", "מנחת", "נסכים", "שאינה", "טעונה", "לבונה", "טעונה", "שמן", "לחם", "הפנים", "שטעון", "לבונה", "אינו", "דין", "שטעון", "שמן", "ת\"ל", "עליה", "עליה", "שמן", "ולא", "על", "לחם", "הפנים", "שמן"]
def paragraph9 : List String := ["(ויקרא", "ב,", "טו)", "ושמת", "עליה", "לבונה", "עליה", "לבונה", "ולא", "על", "מנחת", "נסכים", "לבונה"]
def paragraph10 : List String := ["שיכול", "והלא", "דין", "הוא", "ומה", "לחם", "הפנים", "שאינו", "טעון", "שמן", "טעון", "לבונה", "מנחת", "נסכים", "שטעונה", "שמן", "אינו", "דין", "שטעונה", "לבונה", "תלמוד", "לומר", "עליה", "עליה", "לבונה", "ולא", "על", "מנחת", "נסכים", "לבונה"]
def paragraph11 : List String := ["מנחה", "לרבות", "מנחת", "שמיני", "ללבונה", "היא", "להוציא", "שתי", "הלחם", "שלא", "יטענו", "לא", "שמן", "ולא", "לבונה"]
def paragraph12 : List String := ["אמר", "מר", "עליה", "שמן", "ולא", "על", "לחם", "הפנים", "שמן", "אימא", "עליה", "שמן", "ולא", "על", "מנחת", "כהנים", "שמן"]
def paragraph13 : List String := ["מסתברא", "מנחת", "כהנים", "הוה", "ליה", "לרבויי", "שכן", "עשרון", "כלי"]
def paragraph14 : List String := ["חוץ", "וצורה", "הגשה"]
def paragraph15 : List String := ["ואישים"]
def paragraph16 : List String := ["אדרבה", "לחם", "הפנים", "הוה", "ליה", "לרבויי", "שכן", "ציבורא", "חובה", "טמיא"]
def paragraph17 : List String := ["דאכיל", "פיגולא", "בשבתא"]
def paragraph18 : List String := ["מסתברא", "נפש"]
def paragraph19 : List String := ["אמר", "מר", "עליה", "לבונה", "ולא", "על", "מנחת", "נסכים", "לבונה", "אימא", "עליה", "לבונה", "ולא", "על", "מנחת", "כהנים", "לבונה"]
def paragraph20 : List String := ["מסתברא", "מנחת", "כהנים", "הוה", "ליה", "לרבויי", "שכן", "עשרון", "בלול", "בלוג"]
def paragraph21 : List String := ["מוגש", "בגלל", "עצם"]
def paragraph22 : List String := ["אדרבה", "מנחת", "נסכים", "הוה", "ליה", "לרבויי", "שכן", "ציבורא"]
def paragraph23 : List String := ["חובה", "ואיטמי", "בשבתא"]
def paragraph24 : List String := ["מסתברא", "נפש:"]
def paragraph25 : List String := ["מנחה", "לרבות", "מנחת", "שמיני", "ללבונה", "ואימא", "להוציא", "האי", "מאי", "אי", "אמרת", "בשלמא", "לרבות", "שפיר"]
def paragraph26 : List String := ["אלא", "אי", "אמרת", "להוציא", "למה", "לי", "שעה", "מדורות", "לא", "ילפינן:"]
def paragraph27 : List String := ["היא", "להוציא", "שתי", "הלחם", "שלא", "יטענו", "לא", "שמן", "ולא", "לבונה", "ואימא", "להוציא", "מנחת", "כהנים", "מסתברא", "מנחת", "כהנים", "הוה", "ליה", "לרבויי", "שכן", "עשרון"]
def paragraph28 : List String := ["כלי", "מצה", "ועצם", "הגשה", "ואישים"]
def paragraph29 : List String := ["אדרבה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24 ++ paragraph25 ++ paragraph26 ++ paragraph27 ++ paragraph28 ++ paragraph29
def context59ap6 : List String := ["גמ׳", "אמר", "רב", "פפא", "כל", "היכא", "דתנן", "עשר", "תנן", "לאפוקי", "מדרבי", "שמעון", "דאמר", "מחצה", "חלות", "ומחצה", "רקיקין", "יביא", "קמ\"ל", "דלא"]
def context59bp1 : List String := ["שתי", "הלחם", "הוה", "ליה", "לרבויי", "שכן", "ציבור", "חובה", "טמיא", "דאכל"]
def context59bp2 : List String := ["פיגולא", "בשבתא", "מתיר", "תנופה", "בארץ"]
def context59bp3 : List String := ["בזמן", "חדש", "והני", "נפישן"]
def context59bp4 : List String := ["מסתברא", "נפש:"]
inductive Kind where
  | ordinary | libation | bread | loaves | sinner | jealousy | eighth
  deriving DecidableEq
def additions : Kind → Bool × Bool
  | .ordinary => (true,true)
  | .libation => (true,false)
  | .bread => (false,true)
  | .eighth => (true,true)
  | _ => (false,false)
def singleForm (loaves wafers : Nat) := decide (loaves + wafers = 10 ∧ (loaves = 0 ∨ wafers = 0))
def keepIndividual (nefesh : Bool) (ours theirs : Nat) := nefesh || decide (theirs < ours)
def priestOil : List String := ["tenth","vessel","outside","form","presentation","fire"]
def showbread : List String := ["public","obligatory","impurity","eaten","piggul","Sabbath"]
def priestIncense : List String := ["tenth","mixed","log","presentation","independent"]
def libations : List String := ["public","obligatory","impurity","Sabbath"]
def priestBoth : List String := ["tenth","vessel","unleavened","independent","presentation","fire"]
def festival : List String := showbread ++ ["permits","waving","land","fixed time","new grain"]
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context59ap6.drop 1).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «shimon-bar-yochai» then decide ((context59ap6.drop 10).take 2 = ["מדרבי", "שמעון"]) else
  false

theorem both  :
    (inPassage «rav-pappa» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 4 = ["יש", "טעונות", "שמן", "ולבונה"] ∧
     (words.drop 19).take 6 = ["מנחת", "הסולת", "והמחבת", "והמרחשת", "והחלות", "והרקיקין"] ∧
     (words.drop 25).take 12 = ["מנחת", "כהנים", "מנחת", "כהן", "משיח", "מנחת", "עובד", "כוכבים", "מנחת", "נשים", "מנחת", "העומר"]) ∧
    (additions .ordinary = (true,true) ∧ singleForm 10 0 = true ∧ singleForm 5 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem remaining  :
    ((words.drop 37).take 7 = ["מנחת", "נסכים", "טעונה", "שמן", "ואין", "טעונה", "לבונה"] ∧
     (words.drop 44).take 7 = ["לחם", "הפנים", "טעון", "לבונה", "ואין", "טעון", "שמן"] ∧
     (words.drop 51).take 6 = ["שתי", "הלחם", "ומנחת", "חוטא", "ומנחת", "קנאות"]) ∧
    (additions .libation = (true,false) ∧ additions .bread = (false,true) ∧ [Kind.loaves,.sinner,.jealousy].map additions = List.replicate 3 (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem restrictOil  :
    ((words.drop 68).take 3 = ["ונתת", "עליה", "שמן"] ∧
     (words.drop 88).take 8 = ["לחם", "הפנים", "שטעון", "לבונה", "אינו", "דין", "שטעון", "שמן"]) ∧
    ((additions .libation).1 = true ∧ (additions .bread).2 = true ∧ (additions .bread).1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem restrictIncense  :
    ((words.drop 108).take 3 = ["ושמת", "עליה", "לבונה"] ∧
     (words.drop 130).take 8 = ["מנחת", "נסכים", "שטעונה", "שמן", "אינו", "דין", "שטעונה", "לבונה"]) ∧
    ((additions .bread).2 = true ∧ (additions .libation).1 = true ∧ (additions .libation).2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem inclusion  :
    ((words.drop 148).take 5 = ["מנחה", "לרבות", "מנחת", "שמיני", "ללבונה"] ∧
     (words.drop 153).take 4 = ["היא", "להוציא", "שתי", "הלחם"]) ∧
    ((additions .eighth).2 = true ∧ additions .loaves = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem sixReasons  :
    ((words.drop 172).take 8 = ["אימא", "עליה", "שמן", "ולא", "על", "מנחת", "כהנים", "שמן"] ∧
     (words.drop 186).take 3 = ["שכן", "עשרון", "כלי"] ∧
     (words.drop 189).take 3 = ["חוץ", "וצורה", "הגשה"] ∧
     (words.drop 192).take 1 = ["ואישים"]) ∧
    (priestOil.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem tie  :
    ((words.drop 199).take 4 = ["שכן", "ציבורא", "חובה", "טמיא"] ∧
     (words.drop 203).take 3 = ["דאכיל", "פיגולא", "בשבתא"] ∧
     (words.drop 206).take 2 = ["מסתברא", "נפש"]) ∧
    (showbread.length = priestOil.length ∧ keepIndividual false priestOil.length showbread.length = false ∧ keepIndividual true priestOil.length showbread.length = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem fiveReasons  :
    ((words.drop 217).take 8 = ["אימא", "עליה", "לבונה", "ולא", "על", "מנחת", "כהנים", "לבונה"] ∧
     (words.drop 231).take 4 = ["שכן", "עשרון", "בלול", "בלוג"] ∧
     (words.drop 235).take 3 = ["מוגש", "בגלל", "עצם"]) ∧
    (priestIncense.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem fourReasons  :
    ((words.drop 238).take 6 = ["אדרבה", "מנחת", "נסכים", "הוה", "ליה", "לרבויי"] ∧
     (words.drop 246).take 3 = ["חובה", "ואיטמי", "בשבתא"] ∧
     (words.drop 249).take 2 = ["מסתברא", "נפש:"]) ∧
    (libations.length = 4 ∧ libations.length < priestIncense.length ∧ keepIndividual true priestIncense.length libations.length = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem specialOccasion (includeIt : Bool) :
    ((words.drop 256).take 4 = ["ואימא", "להוציא", "האי", "מאי"] ∧
     (words.drop 271).take 4 = ["שעה", "מדורות", "לא", "ילפינן:"]) ∧
    ((if includeIt then (additions .eighth).2 else false) = includeIt) := by
  refine ⟨by decide, ?_⟩
  cases includeIt <;> decide

theorem twoLoaves  :
    ((words.drop 285).take 5 = ["ואימא", "להוציא", "מנחת", "כהנים", "מסתברא"] ∧
     (words.drop 297).take 5 = ["כלי", "מצה", "ועצם", "הגשה", "ואישים"] ∧
     (words.drop 302).take 1 = ["אדרבה"]) ∧
    (((context59bp1.drop 0).take 5 = ["שתי", "הלחם", "הוה", "ליה", "לרבויי"] ∧ (context59bp2.drop 2).take 3 = ["מתיר", "תנופה", "בארץ"] ∧ (context59bp3.drop 0).take 4 = ["בזמן", "חדש", "והני", "נפישן"] ∧ (context59bp4.drop 0).take 2 = ["מסתברא", "נפש:"]) ∧ (priestBoth.length = 6 ∧ festival.length = 11 ∧ keepIndividual false priestBoth.length festival.length = false ∧ keepIndividual true priestBoth.length festival.length = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OilAndIncenseInFourCombinations
