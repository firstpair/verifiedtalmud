import VerifiedTalmud.Catalog
/-! 1:6:1. Number the festival from day one and assume a distinct final day. Compare the final day with the next day under the stated window. After the first day has been missed, ask whether any day at or after the current day remains within the window. The limit concerns the missed festival alone. -/
namespace Talmud.TheLastFestivalDayStillCounts
open Catalog

def words : List String := ["משנה:", "מִי", "שֶׁלֹּא", "חָג", "בְּיוֹם", "טוֹב", "הָרִאשׁוֹן", "שֶׁל", "חָג", "חוֹגֵג", "אֶת", "כָּל", "הָרֶגֶל", "וְיוֹם", "טוֹב", "הָאַחֲרוֹן.", "עָבַר", "הָרֶגֶל", "וְלֹא", "חָג", "אֵינוֹ", "חַיָיב", "בְּאַחֲרָיוּתוֹ.", "עַל", "זֶה", "נֶאֱמַר", "מְעוּוָת", "לֹא", "יוּכַל", "לִתְקוֹן", "וְחֶסְרוֹן", "לֹא", "יוּכַל", "לְהִימָּנוֹת:"]

abbrev makeup1027 (last day : Nat) := 1 < day ∧ day ≤ last

theorem textualCase (last : Nat) :
    ((words.drop 1).take 15 = ["מִי", "שֶׁלֹּא", "חָג", "בְּיוֹם", "טוֹב", "הָרִאשׁוֹן", "שֶׁל", "חָג", "חוֹגֵג", "אֶת", "כָּל", "הָרֶגֶל", "וְיוֹם", "טוֹב", "הָאַחֲרוֹן."]) ∧
    (1 < last → makeup1027 last last ∧ ¬ makeup1027 last (last+1)) := by
  refine ⟨by decide, ?_⟩
  unfold makeup1027
  omega

theorem consequence (now last : Nat) :
    ((words.drop 16).take 7 = ["עָבַר", "הָרֶגֶל", "וְלֹא", "חָג", "אֵינוֹ", "חַיָיב", "בְּאַחֲרָיוּתוֹ."] ∧
     (words.drop 26).take 8 = ["מְעוּוָת", "לֹא", "יוּכַל", "לִתְקוֹן", "וְחֶסְרוֹן", "לֹא", "יוּכַל", "לְהִימָּנוֹת:"]) ∧
    (1 < now → ((¬ ∃ d, now ≤ d ∧ makeup1027 last d) ↔ last < now)) := by
  refine ⟨by decide, ?_⟩
  unfold makeup1027
  intro h
  constructor
  · intro none
    apply Classical.byContradiction
    intro hn
    exact none ⟨now, Nat.le_refl now, h, by omega⟩
  · rintro hl ⟨d, hd, _, hlast⟩
    omega

end Talmud.TheLastFestivalDayStillCounts
