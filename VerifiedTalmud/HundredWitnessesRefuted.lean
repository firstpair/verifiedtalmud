import VerifiedTalmud.Catalog
/-! 1:5:2. Any set of witnesses refutes another; “witnesses” covers even a hundred. The halakhah quotes Rebbi Yose of the Mishnah, the Tanna. Yes, and the verse extends it to civil cases as well. -/
namespace Talmud.HundredWitnessesRefuted
open Catalog

def words : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹסֵי", "בַּמֶּה", "דְבָרִים", "אֲמוּרִים", "כול׳.", "יֵאָמֵר", "דִּינֵי", "מָמוֹנוֹת", "וְאַל", "יֵאָמֵר", "דִּינֵי", "נְפָשׁוֹת.", "שֶׁאִילּוּ", "נֶאֱמַר", "דִּינֵי", "מָמוֹנוֹת", "וְלֹא", "נֶאֱמַר", "דִּינֵי", "נְפָשׁוֹת", "הָיִיתִי", "אוֹמֵר.", "דִּינֵי", "מָמוֹנוֹת", "הַקַּלִּים", "שְׁלֹשָׁה", "מְזַמְמִין", "אֶת", "הַשְּׁנַיִם", "וּשְׁנַיִם", "אֵין", "מְזַמִּין", "אֶת", "הַשְּׁלֹשָׁה.", "מְנַיִין", "אֲפִילּוּ", "מֵאָה.", "תַּלְמוּד", "לוֹמַר", "עֵדִים.", "אוֹ", "אִילּוּ", "נֶאֱמַר", "דִּינֵי", "נְפָשׁוֹת", "וְלֹא", "נֶאֱמַר", "דִּינֵי", "מָמוֹנוֹת", "הָיִיתִי", "אוֹמֵר.", "דִּינֵי", "נְפָשׁוֹת", "הַחֲמוּרִין", "שְׁנַיִם", "מְזַמִּין", "אֶת", "הַשְּׁלֹשָׁה", "שְׁלֹשָׁה", "אֵינָן", "מְזִימִין", "אֶת", "הַשְּׁנַיִם.", "מְנַיִין", "אֲפִילּוּ", "הֵן", "מֵאָה.", "תַּלְמוּד", "לוֹמַר", "עֵדִים."]

abbrev canRefute (refuters refuted : Nat) : Prop := 2 ≤ refuters ∧ 2 ≤ refuted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 4 = ["אָמַר", "רִבִּי", "יוֹסֵי", "בַּמֶּה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 37).take 6 = ["מְנַיִין", "אֲפִילּוּ", "מֵאָה.", "תַּלְמוּד", "לוֹמַר", "עֵדִים."]) ∧
    (a = 2 → b = 100 → canRefute a b) := by
  refine ⟨by decide, ?_⟩
  unfold canRefute
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 57).take 4 = ["שְׁנַיִם", "מְזַמִּין", "אֶת", "הַשְּׁלֹשָׁה"]) ∧
    (a = 2 → b = 3 → canRefute a b) := by
  refine ⟨by decide, ?_⟩
  unfold canRefute
  omega

end Talmud.HundredWitnessesRefuted
