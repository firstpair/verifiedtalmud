import VerifiedTalmud.Catalog
/-! 9:5:3. The first flag marks a shorn animal, the second one the Torah separated, such as an animal used for bestiality or worshipped. A shorn lamb is not perfect. Ben Bag Bag is taken to be Yoḥanan ben Bag Bag. The flags are as before. Rebbi Abun reads it as excluding the animals the Torah separated; he is not named, because the catalog has two entries for this Jerusalem Talmud spelling. -/
namespace Talmud.ShornLambNotPerfect
open Catalog

def words : List String := ["תַּנֵּי.", "בֶּן", "בַּגְבָּג", "אוֹמֵר.", "שֶׂה", "תָמִים.", "אֵין", "גִּיזְה", "תְמִימָה.", "וְהָתַנֵּי.", "מִן", "הַצֹּאן.", "לְהוֹצִיא", "אֶת", "הַחֲלָקִים", "שֶׁבָּהֶן.", "אָמַר", "רִבִּי", "אָבּוּן.", "לְהוֹצִיא", "מָה", "שֶׁחִלְקָה", "[לָךְ", "הַתּוֹרָה].", "רוֹבַע", "וְנִרְבָּע", "וּמוקְצֶה", "וְנֶעֱבַד."]

abbrev perfectLamb (shorn excludedByTorah : Bool) : Bool := !shorn && !excludedByTorah

def inPassage (p : Person) : Bool :=
  if p = «yochanan-ben-bag-bag» then decide ((words.drop 1).take 2 = ["בֶּן", "בַּגְבָּג"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «yochanan-ben-bag-bag» = true ∧
     (words.drop 4).take 5 = ["שֶׂה", "תָמִים.", "אֵין", "גִּיזְה", "תְמִימָה."]) ∧
    (perfectLamb true x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (s : Bool) :
    (inPassage «yochanan-ben-bag-bag» = true ∧
     (words.drop 19).take 3 = ["לְהוֹצִיא", "מָה", "שֶׁחִלְקָה"]) ∧
    (perfectLamb s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShornLambNotPerfect
