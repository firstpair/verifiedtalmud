import VerifiedTalmud.Catalog
/-! 2:2:8. The flags mark impurity and the countryside. Rebbi Isaac bar Eliashiv asks whether such produce may not be redeemed; Rebbi Jonah answers him. The flags mark sanctified food and redemption in order to feed it to dogs. That is not done, and impure produce in the countryside could only go to dogs. -/
namespace Talmud.ImpureTitheNotForDogs
open Catalog

def words : List String := ["רִבִּי", "יִצְחָק", "בַּר", "אֶלְיָשִׁיב", "בָּעֵי", "נִטְמְאוּ", "בִגְבוּלִין", "לֹא", "יִיפָּדוּ", "שֶׁאֵין", "פּוֹדִין", "אֶת", "הַקֳּדָשִׁים", "לְהַאֲכִילָן", "לִכְלָבִים.", "אָמַר", "רִבִּי", "יוֹנָה", "וְהֵן", "נו", "טי", "נו", "טומי."]

abbrev redeemable (impure inCountryside : Bool) := !(impure && inCountryside)
abbrev mayRedeem (sanctified forDogs : Bool) := !(sanctified && forDogs)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-elyashiv» then decide ((words.drop 0).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "אֶלְיָשִׁיב"]) else
  if p = «rabbi-yonah» then decide ((words.drop 15).take 3 = ["אָמַר", "רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yitzhak-b-elyashiv» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 5).take 4 = ["נִטְמְאוּ", "בִגְבוּלִין", "לֹא", "יִיפָּדוּ"]) ∧
    (redeemable true true = false ∧ redeemable false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yitzhak-b-elyashiv» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 9).take 5 = ["שֶׁאֵין", "פּוֹדִין", "אֶת", "הַקֳּדָשִׁים", "לְהַאֲכִילָן"]) ∧
    (mayRedeem true true = false ∧ mayRedeem false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ImpureTitheNotForDogs
