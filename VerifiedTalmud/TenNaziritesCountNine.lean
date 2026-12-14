import VerifiedTalmud.Catalog
/-! 5:4:5–6. Ten wagerers each vowed; one of them must be right, so each counts nine terms. The first flag selects the House of Shammai; the second marks a consecration made in error. Rebbi Yasa is the Jerusalem Talmud spelling of Rabbi Assi; the Rabbi Shimon of the preceding line is taken as the Tanna Rabbi Shimon bar Yoḥai. -/
namespace Talmud.TenNaziritesCountNine
open Catalog

def paragraph5 : List String := ["הָדָא", "הִיא", "דְרִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "אֵינוֹ", "מֵבִיא", "קָרְבָּן", "עַד", "שֶׁיִהְיֶה."]
def paragraph6 : List String := ["תַּנֵּי.", "וְכוּלָּן", "מוֹנִין", "תִּשְׁעָה", "נְזִירִיּוֹת.", "וְהָא", "אִינּוּן", "עֶשֶׂר.", "אֵי", "אֶפְשַׁר", "שֶׁלֹּא", "נִתְקַיְימוּ", "דִּבְרֵי", "אֶחָד", "מֵהֶן.", "אָמַר", "רִבִּי", "יָסָא.", "דְּבֵית", "שַׁמַּי", "הִיא.", "דְּבֵית", "שַׁמַּי", "אוֹמְרִים.", "הֶקְדֵּשׁ", "טָעוּת", "הֶקְדֵּשׁ."]

def words : List String := paragraph5 ++ paragraph6
abbrev counted (vows : Nat) : Nat := vows - 1
abbrev consecrationHolds (shammai inError : Bool) : Bool := !inError || shammai

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 1 = ["שִׁמְעוֹן"]) else
  if p = «rabbi-assi» then decide ((words.drop 26).take 2 = ["רִבִּי", "יָסָא."]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 11).take 3 = ["וְכוּלָּן", "מוֹנִין", "תִּשְׁעָה"]) ∧
    (counted 10 = 9) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 34).take 2 = ["הֶקְדֵּשׁ", "טָעוּת"]) ∧
    (consecrationHolds s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TenNaziritesCountNine
