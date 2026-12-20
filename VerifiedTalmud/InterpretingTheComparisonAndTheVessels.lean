import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 52a:15, 52a:18, 52a:27. Compare taking the description to characterize the whole event with the alternative reading about the onset, associated with the report of Abba Yosei ben Dostai. Accepting both interpretations as possible makes the phrase insufficient to force the former. Count the four listed points of resemblance on the human side and two on the offering side, as the reply does. Equal additions to both lists preserve the strict comparison. For the parenthetical attribution to Rabbi Eliezer, encode the stated progression in the observer’s estimation from gold to silver to earthenware. The final image of loss without repair belongs at the unique bottom rank. -/
namespace Talmud.InterpretingTheComparisonAndTheVessels
open Catalog

def paragraph15 : List String := ["ומאן", "דיליף", "מבני", "אהרן", "מנא", "ליה", "דכתי'", "(ויקרא", "י,", "ב)", "וימותו", "לפני", "ה'", "כעין", "מיתה"]
def paragraph18 : List String := ["ונילף", "מפרים", "הנשרפים", "מה", "להלן", "שריפה", "ממש", "אף", "כאן", "שריפה", "ממש"]
def paragraph27 : List String := ["אמר", "רבי", "(אליעזר)"]
def context52ap16 : List String := ["ואידך", "ההוא", "שריפה", "ממש", "הואי", "ומאי", "דכתיב", "וימותו", "דאתחיל", "בהו", "מגואי", "כעין", "מיתה", "דתניא", "אבא", "יוסי", "בן", "דוסתאי", "אומר", "שני", "חוטין", "של", "אש", "יצאו", "מבית", "קודש", "הקדשים", "ונחלקו", "לארבע", "ונכנסו", "שנים", "בחוטמו", "של", "זה", "ושנים", "בחוטמו", "של", "זה", "ושרפום"]
def context52ap19 : List String := ["מסתברא", "מאדם", "הוה", "ליה", "למילף", "שכן", "אדם", "חוטא", "נשמה", "פיגול"]
def context52ap20 : List String := ["אדרבה", "מפרים", "הנשרפים", "הוה", "ליה", "למילף", "שכן", "מכשיר", "לדורות"]
def context52ap21 : List String := ["הנך", "נפישין"]
def context52bp1 : List String := ["למה", "תלמיד", "חכם", "דומה", "לפני", "עם", "הארץ", "בתחלה", "דומה", "לקיתון", "של", "זהב", "סיפר", "הימנו", "דומה", "לקיתון", "של", "כסף", "נהנה", "ממנו", "דומה", "לקיתון", "של", "חרש", "כיון", "שנשבר", "שוב", "אין", "לו", "תקנה"]
def words : List String := paragraph15 ++ paragraph18 ++ paragraph27

inductive Vessel where
  | gold | silver | clay
  deriving DecidableEq
def rank : Vessel → Nat
  | .gold => 2
  | .silver => 1
  | .clay => 0
def description (overall onset : Bool) := overall || onset

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 3).take 1 = ["אהרן"]) else
  if p = «abba-yose-b-dostai» then decide ((context52ap16.drop 14).take 4 = ["אבא", "יוסי", "בן", "דוסתאי"]) else
  if p = «rabbi-eliezer-vessels» then decide ((words.drop 27).take 2 = ["רבי", "(אליעזר)"]) else
  false

theorem phrase (w o : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «abba-yose-b-dostai» = true ∧
     (context52ap16.drop 8).take 5 = ["דאתחיל", "בהו", "מגואי", "כעין", "מיתה"] ∧
     (words.drop 10).take 5 = ["וימותו", "לפני", "ה'", "כעין", "מיתה"]) ∧
    ((description w o = true ∧ w = false) ↔ w = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases o <;> decide

theorem numberOfFeatures (n : Nat) :
    ((context52ap19.drop 6).take 4 = ["אדם", "חוטא", "נשמה", "פיגול"] ∧
     (context52ap20.drop 7).take 2 = ["מכשיר", "לדורות"] ∧
     (context52ap21.drop 0).take 2 = ["הנך", "נפישין"] ∧
     (words.drop 15).take 3 = ["ונילף", "מפרים", "הנשרפים"]) ∧
    (2+n < 4+n ∧ (4+n)-(2+n) = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem threeVessels (v : Vessel) :
    (inPassage «rabbi-eliezer-vessels» = true ∧
     (context52bp1.drop 7).take 17 = ["בתחלה", "דומה", "לקיתון", "של", "זהב", "סיפר", "הימנו", "דומה", "לקיתון", "של", "כסף", "נהנה", "ממנו", "דומה", "לקיתון", "של", "חרש"] ∧
     (context52bp1.drop 24).take 6 = ["כיון", "שנשבר", "שוב", "אין", "לו", "תקנה"] ∧
     (words.drop 26).take 3 = ["אמר", "רבי", "(אליעזר)"]) ∧
    (rank .clay < rank .silver ∧ rank .silver < rank .gold ∧ (rank v = 0 ↔ v = .clay)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.InterpretingTheComparisonAndTheVessels
