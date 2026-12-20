import VerifiedTalmud.Catalog
/-! 10:4:1. Use the stated permission for the one-window case. In the shared case use the dimensions given by Aḥa in Yoḥanan’s name and assume no transfer across the ledge. Compare use by either side with transfer between them. In the reported permission the latter remains excluded for every qualifying ledge. -/
namespace Talmud.WindowLedgeAndTwoDomains
open Catalog

def words : List String := ["משנה:", "זִיז", "שֶׁלִּפְנֵי", "הַחַלּוֹן", "נוֹתְנִין", "עָלָיו", "וְנוֹטְלִין", "מִמֶּנּוּ", "בַשַּׁבָּת."]
def context10s4p2 : List String := ["הלכה:", "לֹא", "אָמַר", "אֶלָּא", "אַחַת", "אֲבָל", "שְׁתַּיִם", "אָסוּר.", "שֶׁאֵין", "שְׁתֵּי", "רְשׁוּיוֹת", "מִשְׁתַּמְּשׁוֹת", "בִּרְשׁוּת", "אַחַת.", "בְּשֶׁאֵין", "בָּהֶן", "רוֹחָב", "אַרְבָּעָה.", "אֲבָל", "יֵשׁ", "בָּהֶן", "רוֹחָב", "אַרְבָּעָה", "הָדָא", "דָמַר", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "זִיזִין", "וּכְתָלִין", "שֶׁגְּבוֹהִין", "עֲשָׂרָה", "וּרְחָבִין", "אַרְבָּעָה", "מוּתָּר", "לְכָאן", "וּלְכָאן.", "וּבִלְבַד", "שֶׁלֹּא", "יַחֲלִיף."]


def useLedge (two transfer : Bool) (height width : Nat) : Prop :=
  transfer = false ∧ (two = false ∨ 10 ≤ height ∧ 4 ≤ width)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((context10s4p2.drop 25).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context10s4p2.drop 27).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem sharedLedge (h w : Nat) :
    (inPassage «rav-aha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 8 = ["זִיז", "שֶׁלִּפְנֵי", "הַחַלּוֹן", "נוֹתְנִין", "עָלָיו", "וְנוֹטְלִין", "מִמֶּנּוּ", "בַשַּׁבָּת."]) ∧
    ((useLedge false false h w ∧ ¬ useLedge true false h w) ↔ h < 10 ∨ w < 4) := by
  refine ⟨by decide, ?_⟩
  simp [useLedge] <;> omega

theorem noBridge (h w : Nat) :
    (inPassage «rav-aha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context10s4p2.drop 39).take 3 = ["וּבִלְבַד", "שֶׁלֹּא", "יַחֲלִיף."] ∧
     (words.drop 4).take 5 = ["נוֹתְנִין", "עָלָיו", "וְנוֹטְלִין", "מִמֶּנּוּ", "בַשַּׁבָּת."]) ∧
    (10 ≤ h → 4 ≤ w → useLedge true false h w ∧ ¬ useLedge true true h w) := by
  refine ⟨by decide, ?_⟩
  simp [useLedge] <;> omega

end Talmud.WindowLedgeAndTwoDomains
