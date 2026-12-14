import VerifiedTalmud.Catalog
/-! 1:11:1. The first flag says the offering can be vowed or donated; the second that it is the Pesaḥ. The Pesaḥ is the stated difference: it is offered only on the public altar. Anything that cannot be vowed or donated is not offered on a private altar; what can be vowed or donated, other than the Pesaḥ, is. -/
namespace Talmud.PublicAndPrivateAltar
open Catalog

def words : List String := ["משנה:", "אֵין", "בֵּין", "בָּמָה", "גְּדוֹלָה", "לְבָמָה", "קְטַנָּה", "אֶלָּא", "פְּסָחִים.", "זֶה", "הַכְּלָל", "כָּל", "שֶׁהוּא", "נִידָּר", "וְנִידָּב", "קָרֵב", "בַּבָּמָה.", "וְכָל", "שֶׁאֵינוֹ", "לֹא", "נִידָּר", "וְלֹא", "נִידָּב", "אֵינוֹ", "קָרֵב", "בָּבָּמָה:"]

abbrev onPrivateAltar (vowable isPesah : Bool) : Bool := vowable && !isPesah

theorem textualCase (v : Bool) :
    ((words.drop 1).take 8 = ["אֵין", "בֵּין", "בָּמָה", "גְּדוֹלָה", "לְבָמָה", "קְטַנָּה", "אֶלָּא", "פְּסָחִים."]) ∧
    (onPrivateAltar v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (p : Bool) :
    ((words.drop 17).take 9 = ["וְכָל", "שֶׁאֵינוֹ", "לֹא", "נִידָּר", "וְלֹא", "נִידָּב", "אֵינוֹ", "קָרֵב", "בָּבָּמָה:"]) ∧
    (onPrivateAltar false p = false ∧ onPrivateAltar true false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PublicAndPrivateAltar
