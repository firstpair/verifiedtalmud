import VerifiedTalmud.Catalog
/-! 3:2:3. Distances are in mils, seven to one town and nine to the other. Rabbi La so explains the case of Tiberias and Sepphoris that Rabbi Zeira ties to a secondary court. Each flag marks a litigant who asks for the great court. The one who asks for the great court is heeded. -/
namespace Talmud.GreaterCourtRequest
open Catalog

def words : List String := ["וּלְעוֹלָם", "זֶה", "פוֹסֵל", "וְזֶה", "מֵבִיא.", "אָמַר", "רִבִּי", "זֵירָא.", "בִּטְפֵילָה", "שָׁנוּ.", "אָמַר", "רִבִּי", "לָא.", "וְהַאי", "דָּמַר", "רִבִּי", "לָעְזָר.", "זֶה", "אָמַר", "בְּטִיבֵּרְיָא.", "וְזֶה", "אָמַר", "בִּצִיפּוֹרִי.", "בְּאִינּוּן", "דַּהֲווֹן", "יְהִיבִין", "בְּחָדָא", "מִשְׁכְּנָא.", "מִן", "הָכָא", "לְהָכָא", "ז׳", "מִילִין.", "מִן", "הָכָא", "לְהָכָא", "ט׳", "מִילִין.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וְאַתְּ", "שְׁמַע", "מִינָּהּ.", "תְּרֵין", "בְּנֵי", "נַשׁ", "הֲוָה", "לוֹן", "דִּין", "בְּטִיבֵּרְיָה.", "זֶה", "אוֹמֵר.", "בְּבֵית", "דִּין", "הַגָּדוֹל.", "וְזֶה", "אוֹמֵר.", "בְּבֵית", "דִּין", "הַקָּטָן.", "שׁוֹמְעִין", "לָזֶה", "שֶׁאָמַר.", "בְּבֵית", "דִּין", "הַגָּדוֹל."]

abbrev toGreatCourt (aAsks bAsks : Bool) := aAsks || bAsks

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 6).take 2 = ["רִבִּי", "זֵירָא."]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 11).take 2 = ["רִבִּי", "לָא."]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 28).take 5 = ["מִן", "הָכָא", "לְהָכָא", "ז׳", "מִילִין."]) ∧
    (a = 7 → b = 9 → a < b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 61).take 3 = ["שׁוֹמְעִין", "לָזֶה", "שֶׁאָמַר."]) ∧
    (toGreatCourt true b = true ∧ toGreatCourt a true = true ∧ toGreatCourt false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.GreaterCourtRequest
