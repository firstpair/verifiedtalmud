import VerifiedTalmud.Catalog
/-! 3:1:1. Assume the obligation remains whenever the initial separation fails. Only uncertainty combines respect for the first portion with another separation. For the two doubtful portions the smaller amount governs only at a common destination. Ignore other contributions. -/
namespace Talmud.DoubtAboutTheTimeOfSouring
open Catalog

def words : List String := ["משנה:", "הַתּוֹרֵם", "קִישׁוּת", "וְנִמְצָא", "מָרָה", "אֲבַטִּיחַ", "וְנִמְצְאָה", "סָרוּחַ", "תְּרוּמָה", "וְיַחְזוֹר", "וְיִתְרוֹם.", "הַתּוֹרֵם", "חָבִית", "שֶׁל", "יַיִן", "וְנִמְצֵאת", "שֶׁל", "חוֹמֶץ", "אִם", "יָדוּעַ", "שֶׁהָיְתָה", "שֶׁל", "חוֹמֶץ", "עַד", "שֶׁלֹּא", "תְרָמָהּ", "אֵינָהּ", "תְּרוּמָה.", "וְאִם", "מִשֶּׁתְּרָמָהּ", "הֶחֱמִיצָה", "הֲרֵי", "זוֹ", "תְרוּמָה.", "וְאִם", "סָפֶק", "תְּרוּמָה", "וְיַחְזוֹר", "וְיִתְרוֹם.", "הָרִאשׁוֹנָה", "אֵינָהּ", "מְדַמַּעַת", "בִּפְנֵי", "עַצְמָהּ", "וְאֵין", "חַיָיבִין", "עַלֶיהָ", "חוֹמֶשׁ", "וְכֵן", "הַשְׁנִיָיה.", "נָפְלָה", "אַחַת", "מֵהֶן", "לְתוֹךְ", "הַחוּלִין", "אֵינָן", "מְדַמְּעָתָן", "נָפְלָה", "שְׁנִיָיה", "לְמָקוֹם", "אַחֵר", "אֵינָהּ", "מְדַמְּעָתָן", "נָפְלָה", "שְׁתֵּיהֶן", "לְמָקוֹם", "אֶחָד", "מְדַמְּעוֹת", "כִּקְטַנָּה", "שֶׁבִּשְׁתֵּיהֶן."]

inductive Timing1830 where | before | after | uncertain deriving DecidableEq
abbrev retain1830 : Timing1830 → Bool | .before => false | _ => true
abbrev replace1830 : Timing1830 → Bool | .after => false | _ => true
abbrev measure1830 (together : Bool) (a b : Nat) := if together then min a b else 0

theorem textualCase (t : Timing1830) :
    ((words.drop 18).take 10 = ["אִם", "יָדוּעַ", "שֶׁהָיְתָה", "שֶׁל", "חוֹמֶץ", "עַד", "שֶׁלֹּא", "תְרָמָהּ", "אֵינָהּ", "תְּרוּמָה."] ∧
     (words.drop 28).take 6 = ["וְאִם", "מִשֶּׁתְּרָמָהּ", "הֶחֱמִיצָה", "הֲרֵי", "זוֹ", "תְרוּמָה."] ∧
     (words.drop 34).take 5 = ["וְאִם", "סָפֶק", "תְּרוּמָה", "וְיַחְזוֹר", "וְיִתְרוֹם."]) ∧
    ((retain1830 t = true ∧ replace1830 t = true) ↔ t = .uncertain) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (same : Bool) (a b : Nat) :
    ((words.drop 57).take 13 = ["נָפְלָה", "שְׁנִיָיה", "לְמָקוֹם", "אַחֵר", "אֵינָהּ", "מְדַמְּעָתָן", "נָפְלָה", "שְׁתֵּיהֶן", "לְמָקוֹם", "אֶחָד", "מְדַמְּעוֹת", "כִּקְטַנָּה", "שֶׁבִּשְׁתֵּיהֶן."]) ∧
    (0 < measure1830 same a b ↔ same = true ∧ 0 < a ∧ 0 < b) := by
  refine ⟨by decide, ?_⟩
  cases same <;> simp [measure1830] <;> omega

end Talmud.DoubtAboutTheTimeOfSouring
