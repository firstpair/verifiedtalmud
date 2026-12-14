import VerifiedTalmud.Catalog
/-! 19b:4. The first flag records that the mourner’s eighth day falls on Shabbat; the second that Shabbat is the eve of a festival. Only the coincidence of the eighth day with Shabbat on the festival eve permits shaving on Friday. -/
namespace Talmud.ShavingBeforeTheFestivalAfterMourning
open Catalog

def words : List String := ["ומודים", "חכמים", "לאבא", "שאול", "כשחל", "שמיני", "שלו", "להיות", "בשבת", "ערב", "הרגל", "שמותר", "לגלח", "בערב", "שבת"]

abbrev mayShaveFriday (eighthOnShabbat shabbatFestivalEve : Bool) := eighthOnShabbat && shabbatFestivalEve

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 1).take 3 = ["חכמים", "לאבא", "שאול"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 4).take 7 = ["כשחל", "שמיני", "שלו", "להיות", "בשבת", "ערב", "הרגל"]) ∧
    (mayShaveFriday true true = true ∧ mayShaveFriday e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 11).take 4 = ["שמותר", "לגלח", "בערב", "שבת"]) ∧
    (mayShaveFriday false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShavingBeforeTheFestivalAfterMourning
