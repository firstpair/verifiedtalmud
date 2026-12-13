import VerifiedTalmud.Catalog
/-! 2:4:12. Separating the first and last clusters from fruit already put in the basket gives three stages. In that comparison the basket restriction excludes exactly the middle stage. For the worker who both picks and carries, local custom explains the first stage and the rule for walking between rows explains the last. Each endpoint invokes one ground exclusively. -/
namespace Talmud.PickingAndCarryingTheGrapes
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "חִיָיה", "אוֹכֵל", "פּוֹעֵל", "אֶשְׁכּוֹל", "רִאשׁוֹן.", "תַּנֵּי", "אֶשְׁכּוֹל", "אַחֲרוֹן.", "רִבִּי", "שְׁמוּאֵל", "בְּשֵׁם", "רִבִּי", "הִילָא", "נְתָנוֹ", "לְסַל", "אָסוּר.", "אָמַר", "רִבִּי", "יוֹסֵי", "לֹא", "כֵן", "צְרִיכָה", "בְּשֶׁהָיָה", "הוּא", "בוֹצֵר", "וְאַחֵר", "מוֹלִִיךְ.", "אֲבָל", "אִם", "הָיָה", "הוּא", "בוֹצֵר", "הוּא", "מוֹלִיךְ", "בִּתְחִילָּה", "אוֹכֵל", "מִשּׁוּם", "הִילְכוֹת", "מְדִינָה.", "וְלִבְסוֹף", "אוֹכֵל", "מִשּׁוּם", "הַפּוֹעֲלִין", "אוֹכְלִין", "בַּהֲלִיכָתָן", "מֵאוּמָן", "לְאוּמָן.", "וּבַחֲזִירָתָן", "לְגַת", "וּבַחֲמוֹר", "שֶׁתְּהֵא", "פוֹרֶקֶת."]

inductive Stage where | first | basket | last deriving DecidableEq
def atEndpoint (s : Stage) := s = .first ∨ s = .last
def barredInBasket (s : Stage) := s = .basket

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 13).take 2 = ["רִבִּי", "הִילָא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 2 = ["רִבִּי", "חִיָיה"]) else
  false

theorem textualCase (s : Stage) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 10 = ["תַּנֵּי", "רִבִּי", "חִיָיה", "אוֹכֵל", "פּוֹעֵל", "אֶשְׁכּוֹל", "רִאשׁוֹן.", "תַּנֵּי", "אֶשְׁכּוֹל", "אַחֲרוֹן."] ∧
     (words.drop 15).take 3 = ["נְתָנוֹ", "לְסַל", "אָסוּר."]) ∧
    (atEndpoint s ↔ ¬ barredInBasket s) := by
  refine ⟨by decide, ?_⟩
  unfold atEndpoint barredInBasket; cases s <;> decide

theorem consequence (s : Stage) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 29).take 12 = ["אֲבָל", "אִם", "הָיָה", "הוּא", "בוֹצֵר", "הוּא", "מוֹלִיךְ", "בִּתְחִילָּה", "אוֹכֵל", "מִשּׁוּם", "הִילְכוֹת", "מְדִינָה."] ∧
     (words.drop 41).take 8 = ["וְלִבְסוֹף", "אוֹכֵל", "מִשּׁוּם", "הַפּוֹעֲלִין", "אוֹכְלִין", "בַּהֲלִיכָתָן", "מֵאוּמָן", "לְאוּמָן."]) ∧
    (atEndpoint s ↔ ((s = .first ∧ s ≠ .last) ∨ (s = .last ∧ s ≠ .first))) := by
  refine ⟨by decide, ?_⟩
  unfold atEndpoint; cases s <;> decide

end Talmud.PickingAndCarryingTheGrapes
