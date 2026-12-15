import VerifiedTalmud.Catalog
/-! 1:2:17. The flags mark a loan (rather than a deposit) and that a peruta’s worth remained. By a loan she is betrothed even with nothing left; by a deposit only if a peruta’s worth remained. He treats a loan like a deposit: betrothal holds only if a peruta’s worth remained. Rebbi Abun compares Rebbi Yose ben Rebbi Jehudah, who treats the allotment like a loan, to him; Rebbi Abun is not named because the catalog mixes its Abun entries. -/
namespace Talmud.AllotmentLikeALoan
open Catalog

def words : List String := ["מִיסְבַּר", "סְבִיר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה.", "אִילֵּין", "יִיעוּדִין", "דְּהָכָא", "קִידּוּשֵׁי", "תוֹרָה", "הֶן.", "אָמַר", "רִבִּי", "אָבוּן.", "אַתְיָיא", "דְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה", "כְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר.", "דְּתַנֵּי.", "בְּפִקָּדוֹן", "שֶׁיֵּשׁ", "לִי", "בְּיָדָךְ.", "וְהָלְכָה", "וּמְצָאַתּוּ", "שֶׁנִּגְנָב", "אוֹ", "שֶׁאָבַד.", "אִם", "נִשְׁתַּיֵיר", "שָׁם", "שָׁוֶה", "פְרוּטָה", "מְקוּדֶּשֶׁת", "וְאִם", "לָאו", "אֵינָהּ", "מְקוּדֶּשֶׁת.", "מִלְוָה", "שֶׁיֵּשׁ", "לִי", "בְּיָדָךְ.", "וְהָלְכָה", "וּמְצָאֲתָהּ", "שֶׁנִּגְנְבָה", "אוֹ", "שֶׁנֶּאֶבְדָה.", "אֲפִילוּ", "לֹא", "נִשְׁתַּיֵיר", "בָּהּ", "שָׁוֶה", "פְרוּטָה", "מְקוּדֶּשֶׁת.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "מִשּׁוּם", "רִבִּי", "מֵאִיר.", "מִלְוָה", "כְפִקָּדוֹן.", "אִם", "נִשְׁתַּיֵיר", "שָׁם", "שָׁוֶה", "פְרוּטָה", "מְקוּדֶּשֶׁת", "וְאִם", "לָאו", "אֵינָהּ", "מְקוּדֶּשֶׁת.", "כְּמַה", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "עֲבִיד", "מִלְוָה", "כְפִיקָּדוֹן", "כֵּן", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יוּדָה", "עֲבִיד", "יִיעוּדִים", "כְּמִלְוָה."]

abbrev betrothedFirst (isLoan perutaLeft : Bool) : Bool := isLoan || perutaLeft
abbrev betrothedRSE (isLoan perutaLeft : Bool) : Bool := perutaLeft
abbrev equatesLoanAndDeposit : Person := «rabbi-shimon-b-elazar»
abbrev inNameOf : Person := «rabbi-meir»
abbrev equatesAllotmentAndLoan : Person := «rabbi-yose-b-yehudah»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 16).take 4 = ["דְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 60).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר"]) else
  if p = «rabbi-meir» then decide ((words.drop 65).take 2 = ["רִבִּי", "מֵאִיר."]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 44).take 4 = ["מִלְוָה", "שֶׁיֵּשׁ", "לִי", "בְּיָדָךְ."]) ∧
    (betrothedFirst true l = true ∧ betrothedFirst false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 67).take 2 = ["מִלְוָה", "כְפִקָּדוֹן."]) ∧
    (equatesLoanAndDeposit = «rabbi-shimon-b-elazar» ∧ inNameOf = «rabbi-meir» ∧ equatesAllotmentAndLoan = «rabbi-yose-b-yehudah» ∧ betrothedRSE true l = betrothedRSE false l ∧ betrothedRSE true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AllotmentLikeALoan
