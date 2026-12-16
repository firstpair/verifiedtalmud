import VerifiedTalmud.Catalog
/-! 21a:16. The first interpretation assigns lamentation to present suffering. The second places the reward signified by melody in the world to come. The last interpretation, supported by Ezekiel, concerns the wicked. Together the two future terms have distinct recipients. -/
namespace Talmud.LamentMelodyAndWoe
open Catalog

def words : List String := ["קינים", "זו", "פורענותן", "של", "צדיקים", "בעולם", "הזה", "וכן", "הוא", "אומר", "(יחזקאל", "לב,", "טז)", "קינה", "היא", "וקוננוה", "והגה", "זו", "מתן", "שכרן", "של", "צדיקים", "לעתיד", "לבא", "וכה\"א", "(תהלים", "צב,", "ד)", "עלי", "הגיון", "בכנור", "והי", "זו", "היא", "פורענותן", "של", "רשעים", "לעתיד", "לבא", "וכן", "הוא", "אומר", "(יחזקאל", "ז,", "כו)", "הוה", "על", "הוה", "תבא"]

inductive Term166 where | lament | melody | woe deriving DecidableEq
open Term166
abbrev future166 (t : Term166) := t != lament
abbrev righteous166 (t : Term166) := t != woe

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 10).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (t : Term166) :
    (inPassage «ezekiel» = true ∧
     (words.drop 0).take 7 = ["קינים", "זו", "פורענותן", "של", "צדיקים", "בעולם", "הזה"] ∧
     (words.drop 16).take 8 = ["והגה", "זו", "מתן", "שכרן", "של", "צדיקים", "לעתיד", "לבא"]) ∧
    ((righteous166 t = true ∧ future166 t = true) ↔ t = melody) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Term166) :
    (inPassage «ezekiel» = true ∧
     (words.drop 31).take 8 = ["והי", "זו", "היא", "פורענותן", "של", "רשעים", "לעתיד", "לבא"] ∧
     (words.drop 45).take 4 = ["הוה", "על", "הוה", "תבא"]) ∧
    ((future166 t = true ∧ righteous166 t = false) ↔ t = woe) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.LamentMelodyAndWoe
