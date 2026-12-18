import VerifiedTalmud.Catalog
/-! 51a:12. Read the verse cited for the instrumental view as one shared onset at the offering ordered by Hezekiah. Take the accompanying sounds to begin together as in this reading. Timing alone leaves the rival accounts of musical primacy open. -/
namespace Talmud.TheStartOfSongInHezekiahsOffering
open Catalog

def words : List String := ["מאי", "טעמא", "דמאן", "דאמר", "עיקר", "שירה", "בכלי", "דכתיב", "(דברי", "הימים", "ב", "כט,", "כז)", "ויאמר", "חזקיהו", "להעלות", "העולה", "להמזבח", "ובעת", "החל", "העולה", "החל", "שיר", "ה'", "והחצוצרות", "ועל", "ידי", "כלי", "דויד", "מלך", "ישראל"]

abbrev together1281 (offering song trumpets instruments : Nat) := offering = song ∧ offering = trumpets ∧ offering = instruments

def inPassage (p : Person) : Bool :=
  if p = «hezekiah» then decide ((words.drop 14).take 1 = ["חזקיהו"]) else
  if p = «king-david» then decide ((words.drop 28).take 1 = ["דויד"]) else
  false

theorem textualCase (o s t i : Nat) :
    (inPassage «hezekiah» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 18).take 6 = ["ובעת", "החל", "העולה", "החל", "שיר", "ה'"]) ∧
    (together1281 o s t i → ¬ o < s) := by
  refine ⟨by decide, ?_⟩
  unfold together1281
  omega

theorem consequence (o s t i : Nat) :
    (inPassage «hezekiah» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 24).take 7 = ["והחצוצרות", "ועל", "ידי", "כלי", "דויד", "מלך", "ישראל"]) ∧
    (together1281 o s t i → t = s ∧ i = s) := by
  refine ⟨by decide, ?_⟩
  unfold together1281
  omega

end Talmud.TheStartOfSongInHezekiahsOffering
