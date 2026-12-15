import VerifiedTalmud.Catalog
/-! 3:2:1. The first flag marks greens already tithed, the second that he drew them, acquiring them. Having acquired them he may not return them untithed. He has not drawn them, so he may return them without tithing. -/
namespace Talmud.ReturningGreensBeforeTithing
open Catalog

def words : List String := ["משנה:", "הָרוֹצֶה", "לַחֲזוֹם", "עָלֵי", "יֶרֶק", "לְהָקֵל", "מִמַּשָּׂאוֹ", "לֹא", "יַשְׁלִיךְ", "עַד", "שֶׁיְּעַשֵּׂר.", "הַלּוֹקֵחַ", "יֶרֶק", "מִן", "הַשּׁוּק", "וְנִמְלַךְ", "לְהַחֲזִיר", "לֹא", "יַחֲזִיר", "עַד", "שֶׁיְּעַשֵּׂר.", "שֶׁאֵינוֹ", "מְעֻשָּׂר", "אֶלָּא", "מִנְיָין.", "הָיָה", "עוֹמֵד", "וְלוֹקֵחַ", "וְרָאָה", "טוֹעַן", "אַחֵר", "יָפֶה", "מִמֶּנּוּ", "מוֹתָּר", "לְהַחֲזִיר", "מִפְּנֵי", "שֶׁלֹּא", "מָשַׁךְ."]

abbrev mayReturn (tithed pulled : Bool) : Bool := tithed || !pulled

theorem textualCase  :
    ((words.drop 17).take 3 = ["לֹא", "יַחֲזִיר", "עַד"]) ∧
    (mayReturn false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 4 = ["מוֹתָּר", "לְהַחֲזִיר", "מִפְּנֵי", "שֶׁלֹּא"]) ∧
    (mayReturn false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReturningGreensBeforeTithing
