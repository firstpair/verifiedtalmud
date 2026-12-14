import VerifiedTalmud.Catalog
/-! 1:4:13. Record the inquiry stated in this line. The flags mark a slave and a parcel of land. The reply places slaves with land. Rabbi Elazar gave the same ruling to the house of Rabbi Yannai. -/
namespace Talmud.CollectingFromSlaves
open Catalog

def words : List String := ["רַב", "יְהוּדָה", "שָׁלַח", "שָׁאַל", "לְרִבִּי", "לָעְזָר.", "מָהוּ", "לִגְבוֹת", "מִן", "הָעֲבָדִים", "בְּקַרְקָעוֹת.", "אָמַר", "לֵיהּ.", "גּוֹבִין", "מִן", "הָעֲבָדִים", "בְּקַרְקָעוֹת.", "הוֹרֵי", "רִבִּי", "לָעְזָר", "לְאִילֵּין", "דְּבֵית", "רִבִּי", "יַנַּאי", "לִגְבוֹת", "מִן", "הָעֲבָדִים", "בְּקַרְקָעוֹת."]

abbrev asked (p : Person) : Option Person := if p = «rav-yehudah-b-yechezkel» then some «rabbi-elazar-b-pedat» else none
abbrev collectible (slave land : Bool) := slave || land

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 1 = ["יְהוּדָה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 1 = ["לָעְזָר."]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 6 = ["רַב", "יְהוּדָה", "שָׁלַח", "שָׁאַל", "לְרִבִּי", "לָעְזָר."]) ∧
    (asked «rav-yehudah-b-yechezkel» = some «rabbi-elazar-b-pedat» ∧ asked «rabbi-elazar-b-pedat» = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 4 = ["גּוֹבִין", "מִן", "הָעֲבָדִים", "בְּקַרְקָעוֹת."]) ∧
    (collectible true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.CollectingFromSlaves
