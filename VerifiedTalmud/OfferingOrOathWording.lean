import VerifiedTalmud.Catalog
/-! 1:1:10. A true flag marks the plain negative wording of Rabbi Bun bar Ḥiyya’s question. A false flag marks the wording of the Mishnah. Rabbi Bun bar Ḥiyya raises this as a question. The model follows the proposal and does not settle it. -/
namespace Talmud.OfferingOrOathWording
open Catalog

def words : List String := ["שֶׁאֵינִי", "אוֹכֵל", "לָךְ", "שֶׁאֵינִי", "טוֹעֵם", "לָךְ.", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "הוֹשַׁעְיָה.", "תּוֹפְשִׂין", "אוֹתוֹ", "מִשֵּׁם", "יַד", "לְקָרְבָּן.", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "בָּעֵי.", "אִם", "אָמַר.", "לֹא", "אוֹכַל", "לָךְ.", "תּוֹפְשִׂין", "אוֹתוֹ", "מִשֵּׁם", "יַד", "לִשְׁבוּעָה.", "אָמַר", "רִבִּי", "יוֹסֵה.", "אוֹרְחֵיהּ", "דְּבַר", "נַשָּׁא", "מֵימַר.", "קָנְתָה", "דְכוּלְכָּה.", "דִּילְמָא", "כּוּלְכָּה", "דְּקָנְתָה."]

abbrev asOath (plainNegative : Bool) := plainNegative

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 17).take 3 = ["בּוּן", "בַּר", "חִיָיה"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 10).take 1 = ["הוֹשַׁעְיָה."]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 11).take 5 = ["תּוֹפְשִׂין", "אוֹתוֹ", "מִשֵּׁם", "יַד", "לְקָרְבָּן."]) ∧
    (asOath w = false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 26).take 5 = ["תּוֹפְשִׂין", "אוֹתוֹ", "מִשֵּׁם", "יַד", "לִשְׁבוּעָה."]) ∧
    (asOath a ≠ asOath b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OfferingOrOathWording
