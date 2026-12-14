import VerifiedTalmud.Catalog
/-! 6:8:1–2. The initial local restriction and the broader reading agree where the two names are distinct. Only a community sharing the name distinguishes the two readings of the permission. -/
namespace Talmud.KaflototLocalUsage
open Catalog

def paragraph1 : List String := ["משנה:", "הַנּוֹדֵר", "מִן", "הַיַּיִן", "מוּתָּר", "בְּיֵין", "תַּפּוּחִים.", "מִן", "הַשֶּׁמֶן", "מוּתָּר", "בְּשֶׁמֶן", "שׁוּמְשְׁמִין.", "מִן", "הַדְּבַשׁ", "מוּתָּר", "בִּדְבַשׁ", "תְּמָרִים.", "מִן", "הַחוֹמֶץ", "מוּתָּר", "בְּחוֹמֶץ", "סִיתְוָונִיּוֹת.", "מִן", "הַכְּרֵשִׁין", "מוּתָּר", "בְּקֶפַלּוֹטוֹת.", "מִן", "הַיָּרָק", "מוּתָּר", "בְּיַרְקוֹת", "שָׂדֶה", "מִפְּנֵי", "שֶׁהוּא", "שֵׁם", "לְוַויי."]
def paragraph2 : List String := ["הלכה:", "הַנּוֹדֵר", "מִן", "הַיַּיִן", "כול׳.", "מַתְנִיתָא", "מָקוֹם", "שֶׁאֵין", "קוֹרִין", "לְקֶפַלּוֹטוֹת", "כְּרֵישִׁין.", "אֲבָל", "בְּמָקוֹם", "שֶׁקּוֹרִין", "לְקֶפַלּוֹטוֹת", "כְּרֵישִׁין", "לֹא", "בְדָא.", "לָכֵן", "צְרִיכָא", "אֲפִילוּ", "בְּמָקוֹם", "שֶׁקּוֹרִין", "לְקֶפַלּוֹטוֹת", "כְּרֵישִׁין.", "מִן", "הַכְּרֵשִׁין", "מוּתָּר", "בְּקֶפַלּוֹטוֹת."]

def words : List String := paragraph1 ++ paragraph2
abbrev restrictive (localName : Bool) := !localName
abbrev inclusiveReading (_ : Bool) := true

theorem textualCase (localUse : Bool) :
    ((words.drop 22).take 4 = ["מִן", "הַכְּרֵשִׁין", "מוּתָּר", "בְּקֶפַלּוֹטוֹת."] ∧
     (words.drop 41).take 5 = ["מָקוֹם", "שֶׁאֵין", "קוֹרִין", "לְקֶפַלּוֹטוֹת", "כְּרֵישִׁין."]) ∧
    (restrictive localUse = inclusiveReading localUse ↔ localUse = false) := by
  refine ⟨by decide, ?_⟩
  cases localUse <;> decide

theorem consequence (u : Bool) :
    ((words.drop 55).take 5 = ["אֲפִילוּ", "בְּמָקוֹם", "שֶׁקּוֹרִין", "לְקֶפַלּוֹטוֹת", "כְּרֵישִׁין."]) ∧
    (restrictive u = false ∧ inclusiveReading u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.KaflototLocalUsage
