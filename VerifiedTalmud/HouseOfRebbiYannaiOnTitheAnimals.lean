import VerifiedTalmud.Catalog
/-! 1:1:11. First flag: the tradition of the House of Rebbi Yannai; second: the animal is alive and unblemished. That tradition forbids sale whether alive or slaughtered, unblemished or blemished. The same flags. By the mishna alone, a slaughtered animal would seem permitted; the Gemara explains the wording from the parallel clause about the firstborn. -/
namespace Talmud.HouseOfRebbiYannaiOnTitheAnimals
open Catalog

def words : List String := ["הַשָּׁחוּט", "מוּתָּר.", "תַּנֵּיי", "דְבֵי", "רִבִּי", "יַנַּאי", "לֹא", "שַׁנְיָיא", "בֵּין", "חַי", "בֵּין", "שָׁחוּט", "בֵּין", "תָּמִים", "בֵּין", "בַּעַל", "מוּם.", "וְלֵיי", "דָא", "מִילָּה", "תְּנָן", "חַי", "וְלֹא", "שָׁחוּט.", "כְּגוֹן", "נִיתְנֵי", "דְבַתְרָהּ", "הַבְּכוֹר", "מוֹכְרִין", "אוֹתוֹ", "תָּמִים", "חַי", "וּבַעַל", "מוּם", "וְשָׁחוּט."]

abbrev saleForbidden (yannaiTradition aliveUnblemished : Bool) : Bool := yannaiTradition || aliveUnblemished

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 5).take 1 = ["יַנַּאי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 6).take 6 = ["לֹא", "שַׁנְיָיא", "בֵּין", "חַי", "בֵּין", "שָׁחוּט"]) ∧
    (saleForbidden true a = true ∧ saleForbidden false true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 19).take 4 = ["מִילָּה", "תְּנָן", "חַי", "וְלֹא"]) ∧
    (saleForbidden false false = false ∧ saleForbidden y true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.HouseOfRebbiYannaiOnTitheAnimals
