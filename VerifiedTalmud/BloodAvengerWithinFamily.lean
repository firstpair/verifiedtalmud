import VerifiedTalmud.Catalog
/-! 2:5:2. A true flag marks a father who killed his son. A false flag marks a brother who killed his brother. Rabbi Sheila bar Bina, who teaches it, is not linked. The second teaching, in the name of Rabbi Eliezer ben Yaakov, reverses both cases. -/
namespace Talmud.BloodAvengerWithinFamily
open Catalog

def words : List String := ["הלכה:", "הָאָב", "גּוֹלֶה", "עַל", "יְדֵי", "הַבֶּן", "כול׳.", "אָמַר", "רִבִּי", "זְעוּרָא.", "תַּנָּא", "רִבִּי", "שִׁילָא", "בַּר", "בִּינָה.", "כִּלְפִי", "שֶׁנֶּאֱמַר", "גּוֹאֵל", "הַדָּם", "הוּא", "יָמִית", "אֶת", "הָרוֹצֵחַ.", "הֲרֵי", "מִי", "שֶׁהִכָּה", "אֶת", "בְּנוֹ", "אֵין", "בְּנוֹ", "הַשֵּׁינִי", "נַעֲשֶׂה", "גּוֹאֵל", "הַדָּם", "לְהָמִית", "אֶת", "אָבִיו.", "אֲבָל", "אָח", "שֶׁהִכָּה", "אֶת", "אָחִיו", "אָחִיו", "הַשֵּׁינִי", "נַעֲשֶׂה", "גּוֹאֵל", "הַדָּם", "לְהָמִית", "אֶת", "אָחִיו.", "תַּנֵּי", "רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב.", "כִּלְפִי", "שֶׁנֶּאֱמַר", "גּוֹאֵל", "הַדָּם", "הוּא", "יָמִית", "אֶת", "הָרוֹצֵחַ.", "הֲרֵי", "מִי", "שֶׁהִכָּה", "אֶת", "בְּנוֹ", "בְּנוֹ", "הַשֵּׁינִי", "נַעֲשֶׂה", "גּוֹאֵל", "הַדָּם", "לְהָמִית", "אֶת", "אָבִיו.", "אֲבָל", "אָח", "שֶׁהִכָּה", "אָחִיו", "אֵין", "אָחִיו", "הַשֵּׁינִי", "נַעֲשֶׂה", "גּוֹאֵל", "הַדָּם", "לְהָמִית", "אֶת", "אָחִיו.", "וּמְנַיִין", "אֲפִילּוּ", "אָמַר.", "שֶׁאֵינִי", "יָכוֹל", "לְהַקְבִּילוֹ.", "תַּלְמוּד", "לוֹמַר", "בְּפִגְעוֹ", "בוֹ", "הוּא", "יְמִיתֶינּוּ."]

abbrev avengerFirst (killerIsFather : Bool) := !killerIsFather
abbrev avengerSecond (killerIsFather : Bool) := killerIsFather

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 8).take 2 = ["רִבִּי", "זְעוּרָא."]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 28).take 9 = ["אֵין", "בְּנוֹ", "הַשֵּׁינִי", "נַעֲשֶׂה", "גּוֹאֵל", "הַדָּם", "לְהָמִית", "אֶת", "אָבִיו."]) ∧
    (avengerFirst f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 80).take 9 = ["אֵין", "אָחִיו", "הַשֵּׁינִי", "נַעֲשֶׂה", "גּוֹאֵל", "הַדָּם", "לְהָמִית", "אֶת", "אָחִיו."]) ∧
    (avengerFirst f ≠ avengerSecond f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BloodAvengerWithinFamily
