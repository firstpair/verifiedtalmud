import VerifiedTalmud.Catalog
/-! 120a:6. 2 means advised, 1 permitted, 0 forbidden; the flags say the husband is of their tribe and that he is fitting for them. Any tribe was permitted. Zelophehad himself is not named: he appears only as the daughters’ father. It is advice to marry only those fitting for them, whatever the tribe. -/
namespace Talmud.DaughtersOfZelophehadAdvised
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "בנות", "צלפחד", "הותרו", "להנשא", "לכל", "השבטים", "שנאמר", "(במדבר", "לו,", "ו)", "לטוב", "בעיניהם", "תהיינה", "לנשים", "אלא", "מה", "אני", "מקיים", "(במדבר", "לו,", "ו)", "אך", "למשפחת", "מטה", "אביהם", "תהיינה", "לנשים", "עצה", "טובה", "השיאן", "הכתוב", "שלא", "ינשאו", "אלא", "להגון", "להן"]

abbrev status (sameTribe fitting : Bool) : Nat := if fitting then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 4 = ["הותרו", "להנשא", "לכל", "השבטים"]) ∧
    (decide (status a b ≥ 1) = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 4 = ["עצה", "טובה", "השיאן", "הכתוב"]) ∧
    (status a true = 2 ∧ status a false = 1) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DaughtersOfZelophehadAdvised
