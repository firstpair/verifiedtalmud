import VerifiedTalmud.Catalog
/-! 2:5:1. Place 0 is the chamber, 1 the anteroom, 2 the upper storey; the flag marks a doubt about the blood’s origin. The upper-storey rule (pure in doubt) comes later in the mishna and is modeled only for contrast. Blood of the chamber is impure. Blood in the anteroom is presumed to come from the source, so it is impure whether or not its origin is in doubt. -/
namespace Talmud.ChamberAndAnteroomBlood
open Catalog

def words : List String := ["משנה:", "מָשָׁל", "מָשְׁלוּ", "חֲכָמִים", "בָּאִשָּׁה.", "הַחֶדֶר", "וְהַפְּרוֹזֳדוֹד", "וְהָעֲלִיָיה.", "דַּם", "הַחֶדֶר", "טְמֵאִים.", "נִמְצָא", "בַפְּרוֹזֳדוֹד", "סְפֵיקוֹ", "טָמֵא", "מִפְּנֵי", "שֶׁחֶזְקָתוֹ", "מִן", "הַמָּקוֹר."]

abbrev impureBlood (place : Nat) (doubtful : Bool) : Bool := if place ≤ 1 then true else !doubtful

theorem textualCase  :
    ((words.drop 8).take 3 = ["דַּם", "הַחֶדֶר", "טְמֵאִים."]) ∧
    (impureBlood 0 false = true ∧ impureBlood 0 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 11).take 8 = ["נִמְצָא", "בַפְּרוֹזֳדוֹד", "סְפֵיקוֹ", "טָמֵא", "מִפְּנֵי", "שֶׁחֶזְקָתוֹ", "מִן", "הַמָּקוֹר."]) ∧
    (impureBlood 1 d = true ∧ impureBlood 2 true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ChamberAndAnteroomBlood
