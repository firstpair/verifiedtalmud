import VerifiedTalmud.Catalog
/-! 8:10:2. The rule that land is bought with money the brother left applies even to money deposited with the levir, so that he cannot claim it as heir. The flags mark money left by the brother and money deposited with the heir; the deposit makes no difference. Rebbi Abbahu transmits the explanation in the name of Rebbi Joḥanan; the function maps the reporter to his cited authority. -/
namespace Talmud.BrotherLeftMoneyOnDeposit
open Catalog

def words : List String := ["הלכה:", "הִנִּיחַ", "אָחִיו", "מָעוֹת", "כול׳.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "לָכֵן", "צְרִיכָא", "בְּמוּפְקָדִים", "אֶצְלוֹ.", "שֶׁלֹּא", "תֹאמַר.", "הוֹאִיל", "וַאֲנִי", "הוּא", "הַיּוֹרֵשׁ", "שֶׁלִּי", "הֵן."]

abbrev mustBuyLand (moneyLeft depositedWithHeir : Bool) : Bool := moneyLeft
abbrev authority (reporter : Person) : Person := if reporter = «rabbi-abahu» then «rabbi-yochanan-b-napacha» else reporter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 5).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (d m : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 4 = ["לָכֵן", "צְרִיכָא", "בְּמוּפְקָדִים", "אֶצְלוֹ."]) ∧
    (mustBuyLand true d = true ∧ mustBuyLand m true = mustBuyLand m false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) ∧
    (authority «rabbi-abahu» = «rabbi-yochanan-b-napacha» ∧ authority «rabbi-yochanan-b-napacha» = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrotherLeftMoneyOnDeposit
