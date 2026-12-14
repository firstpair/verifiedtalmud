import VerifiedTalmud.Catalog
/-! 3:6:1. The first flag marks an addition, the second produce from the Land. An addition from outside the Land does not follow the rules of first fruits. Recipients: 1 only a fellow (ḥaver), as a favour (Rebbi Judah); 2 the men of the watch, who share them (the Sages). The Tanna Rabbi Judah bar Ilai is meant. -/
namespace Talmud.AdditionsToFirstFruitsAndTheirOwner
open Catalog

def words : List String := ["משנה:", "אֵימָתַי", "אָמְרוּ", "תּוֹסֶפֶת", "הַבִּיכּוּרִים", "כַּבִּיכּוּרִים.", "בִּזְמַן", "שֶׁהִיא", "בָאָה", "מִן", "הָאָרֶץ.", "וְאִם", "אֵינָהּ", "בָאָה", "מִן", "הָאָרֶץ", "אֵינָהּ", "כַּבִּיכּוּרִים.", "וּלְמָה", "אָמְרוּ", "הַבִּיכּוּרִים", "כְּנִכְסֵי", "כֹהֵן.", "שֶׁהוּא", "קוֹנֶה", "מֵהֶם", "עֲבָדִים", "וְקַרְקָעוֹת", "וּבְהֵמָה", "טְמֵיאָה", "וּבַעַל", "חוֹב", "נוֹטְלָן", "בְּחוֹבוֹ", "וְהָאִשָּׁה", "בִּכְתוּבָתָהּ", "כְּסֵפֶר", "תּוֹרָה.", "וְרִבִּי", "יְהוּדָה", "אוֹמֵר", "אֵין", "נוֹתְנִין", "אוֹתָן", "אֶלָּא", "לֶחָבֵר", "בְּטוֹבָה", "וַחֲכָמִים", "אוֹמְרִים", "נוֹתְנִין", "אוֹתָם", "לְאַנְשֵׁי", "מִשְׁמָר", "וְהֵם", "מְחַלְּקִין", "בֵּינֵיהֶן", "כְּקָדְשֵׁי", "הַמִּקְדָּשׁ."]

abbrev likeFirstFruits (addition fromLand : Bool) : Bool := !addition || fromLand
abbrev recipient (p : Person) : Nat := if p = «rabbi-yehudah-b-ilai» then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 38).take 3 = ["וְרִבִּי", "יְהוּדָה", "אוֹמֵר"]) else
  false

theorem textualCase (a l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 5 = ["בִּזְמַן", "שֶׁהִיא", "בָאָה", "מִן", "הָאָרֶץ."]) ∧
    (likeFirstFruits a l = true ↔ (a = false ∨ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 41).take 6 = ["אֵין", "נוֹתְנִין", "אוֹתָן", "אֶלָּא", "לֶחָבֵר", "בְּטוֹבָה"]) ∧
    (recipient «rabbi-yehudah-b-ilai» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdditionsToFirstFruitsAndTheirOwner
