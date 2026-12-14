import VerifiedTalmud.Catalog
/-! 77b:16–17. The flags mark the Angel of Death and crossing by oar. Rabbi Yehuda ben Pazi links “no galley with oars” to Satan’s “going to and fro”, so neither crosses. Rabbi Pineḥas, citing Rav Huna of Tzippori, has it as fine as locusts’ antennae, then a warp thread at the Sanctuary, a woof thread at the Hall and a small jug’s mouth at the court. Stages are numbered 0 to 3. -/
namespace Talmud.NoOarCrossesTheTempleStream
open Catalog

def paragraph16 : List String := ["אמר", "ר'", "יהודה", "בן", "פזי", "אף", "מלאך", "המות", "אין", "לו", "רשות", "לעבור", "בתוכו", "כתיב", "הכא", "בל", "תלך", "בו", "אני", "שיט", "וכתיב", "התם", "(איוב", "א,", "ז)", "משוט", "בארץ"]
def paragraph17 : List String := ["אמר", "ר'", "פנחס", "משום", "רב", "הונא", "צפוראה", "מעין", "היוצא", "מבית", "קדשי", "הקדשים", "בתחילה", "דומה", "לקרני", "חגבים", "כיון", "שהגיע", "לפתח", "היכל", "נעשה", "כחוט", "של", "שתי", "כיון", "שהגיע", "לאולם", "נעשה", "כחוט", "של", "ערב", "כיון", "שהגיע", "אל", "פתח", "עזרה", "נעשה", "כפי", "פך", "קטן", "והיינו", "דתנן", "ראב\"י", "אומר", "מים"]

def words : List String := paragraph16 ++ paragraph17
abbrev mayCross (angelOfDeath byOar : Bool) := !angelOfDeath && !byOar
abbrev stage (atSanctuary atHall atCourt : Bool) : Nat := if atCourt then 3 else if atHall then 2 else if atSanctuary then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 2).take 3 = ["יהודה", "בן", "פזי"]) else
  if p = «rabbi-pinchas» then decide ((words.drop 29).take 1 = ["פנחס"]) else
  false

theorem textualCase (o a : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-pinchas» = true ∧
     (words.drop 5).take 8 = ["אף", "מלאך", "המות", "אין", "לו", "רשות", "לעבור", "בתוכו"]) ∧
    (mayCross true o = false ∧ mayCross a true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

theorem consequence (s h : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-pinchas» = true ∧
     (words.drop 43).take 8 = ["כיון", "שהגיע", "לפתח", "היכל", "נעשה", "כחוט", "של", "שתי"]) ∧
    (stage s h true = 3 ∧ stage true false false = 1) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.NoOarCrossesTheTempleStream
