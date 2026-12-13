import VerifiedTalmud.Catalog
/-! 1:1:14. Taking six handbreadths to the cubit and comparing only the stated widths, the uniform four-handbreadth test differs from the first report only for a side opening from four through sixty handbreadths. In the first report the first disqualifying whole handbreadth at the side is the sixty-first. The discussion later considers the surviving width as well. -/
namespace Talmud.TwoAccountsOfRavsBreachLimit
open Catalog

def words : List String := ["רַב", "יִרְמְיָה", "בְשֵׂם", "רַב.", "מָבוֹי", "שֶׁנִּפְרָץ", "מִכְּנֶגְדּוֹ", "אַרְבָּעָה.", "מִן", "הַצַּד", "יוֹתֵר", "מֵעֶשֶׂר.", "חֲבֵרַיָיא", "בְשֵׂם", "רַב.", "לֹא", "שַׁנְיָיא.", "בֵּין", "שֶׁכְּנֶגְדּוֹ", "בֵּין", "מִן", "הַצָּד", "אַרְבָּעָה.", "הֲווֹן", "בָּעֵיי", "מֵימַר.", "מָאן", "דָּמַר.", "מִן", "הַצָּד", "יוֹתֵר", "מֵעֶשֶׂר.", "הָא", "עֶשֶׂר", "מוּתָּר.", "בְּשֶׁיֵּשׁ", "שָׁם", "רוֹחָב", "אַרְבָּעָה.", "מָאן", "דָּמַר.", "בֵּין", "מִכְּנֶגְדּוֹ", "בֵּין", "מִן", "הַצָּד", "אַרְבָּעָה.", "בְּשֶׁאֵין", "שָׁם", "רוֹחָב", "אַרְבָּעָה.", "לֹא", "כֵן", "סְבָרִנָן", "מֵימַר.", "רַב", "כְּרִבִּי", "יוֹחָנָן.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "כְּדֵי", "לַעֲשׂוֹת", "כָּל", "הָרְשׁוּת", "כְּאַחַת."]

def breach (side : Bool) (w : Nat) := if side then 60 < w else 4 ≤ w

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 1 = ["רַב."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 59).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (side : Bool) (width : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 4).take 8 = ["מָבוֹי", "שֶׁנִּפְרָץ", "מִכְּנֶגְדּוֹ", "אַרְבָּעָה.", "מִן", "הַצַּד", "יוֹתֵר", "מֵעֶשֶׂר."] ∧
     (words.drop 17).take 6 = ["בֵּין", "שֶׁכְּנֶגְדּוֹ", "בֵּין", "מִן", "הַצָּד", "אַרְבָּעָה."]) ∧
    ((4 ≤ width ∧ ¬ breach side width) ↔ side = true ∧ 4 ≤ width ∧ width ≤ 60) := by
  refine ⟨by decide, ?_⟩
  cases side <;> simp [breach] <;> omega

theorem consequence (w : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 32).take 3 = ["הָא", "עֶשֶׂר", "מוּתָּר."]) ∧
    ((¬ breach true w ∧ breach true (w+1)) ↔ w = 60) := by
  refine ⟨by decide, ?_⟩
  unfold breach
  simp
  omega

end Talmud.TwoAccountsOfRavsBreachLimit
