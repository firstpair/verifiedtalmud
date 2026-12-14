import VerifiedTalmud.Catalog
/-! 3:8:7. The first flag marks a debt for the principal; the second marks the double payment, for which he is not sold. The first flag marks the first sale; the second marks a second theft. For one theft he is sold once; Rebbi Jeremiah then asks about theft from a partnership, left open here. -/
namespace Talmud.SoldForTheftNotForDoublePayment
open Catalog

def words : List String := ["הָאִישׁ", "נִמְכָּר", "בִּגְנֵיבוֹ.", "בִּגְנֵיבוֹ", "וְלֹא", "בִּכְפֵילוֹ.", "בִּגְנֵיבוֹ", "וְלֹא", "בִּזְמֵימוֹ.", "בִּגְנֵיבוֹ", "אֵינוֹ", "נִמְכָּר", "וְנִשְׁנֶה.", "וְאֵין", "לוֹ", "עָלָיו", "דָּמִים.", "מֵעַתָּה", "בִּגְנֵיבָה", "אַחַת", "אֲבָל", "בִּשְׁתֵּי", "גְנֵיבוֹת", "נִמְכָּר", "וְנִשְׁנֶה.", "רִבִּי", "יִרְמְיָה", "בָּעֵי.", "גָּנַב", "מִשֶּׁלַּשּׁוּתָפוּת", "מָה", "אַתְּ", "עֲבַד", "לָהּ.", "כִּגְנֵיבָה", "אַחַת", "כִשְׁתֵּי", "גְנֵיבוֹת.", "הָיָה", "גוֹנֵב", "וּמוֹצִיא", "בַלָּיְלָה.", "נֵימַר.", "אִם", "יָדְעוּ", "בּוֹ", "הַבְּעָלִים", "בֵּנְתַיִים.", "שְׁתֵי", "גְנֵיבוֹת", "הֵן.", "וְאִם", "לָאו", "גְּנֵיבָה", "אַחַת", "הִיא."]

abbrev soldFor (principal doublePayment : Bool) := principal && !doublePayment
abbrev soldAgain (firstSale secondTheft : Bool) := firstSale && secondTheft

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 25).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 3 = ["בִּגְנֵיבוֹ", "וְלֹא", "בִּכְפֵילוֹ."]) ∧
    (soldFor true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 20).take 5 = ["אֲבָל", "בִּשְׁתֵּי", "גְנֵיבוֹת", "נִמְכָּר", "וְנִשְׁנֶה."]) ∧
    (soldAgain true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SoldForTheftNotForDoublePayment
