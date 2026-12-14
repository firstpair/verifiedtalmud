import VerifiedTalmud.Catalog
/-! 62a:12–13. The first flag marks greeting first, the second answering with shalom after their greeting. Rav Ḥisda greeted first, so he never doubled it. Rav Kahana, who answered “peace to the master”, is left unnamed until the catalog separates the Rav Kahanas. The flags mark their festival and entering their house. On their festival one may not enter to greet them, but one may greet them in the market. Rav Yeiva has no catalog entry. -/
namespace Talmud.GreetingGentilesOnTheirFestival
open Catalog

def paragraph12 : List String := ["ואין", "כופלין", "שלום", "לעובד", "כוכבים:", "רב", "חסדא", "מקדים", "ויהיב", "להו", "שלמא", "רב", "כהנא", "א\"ל", "שלמא", "למר:"]
def paragraph13 : List String := ["ושואלין", "בשלומן:", "השתא", "אחזוקי", "מחזקינן", "שואלין", "בשלומן", "מיבעיא", "אמר", "רב", "ייבא", "לא", "נצרכא", "אלא", "ליום", "חגם", "דתניא", "לא", "יכנס", "אדם", "לביתו", "של", "עובד", "כוכבים", "ביום", "חגו", "ויתן", "לו", "שלום", "מצאו", "בשוק", "נותן", "לו", "בשפה", "רפה", "ובכובד", "ראש"]

def words : List String := paragraph12 ++ paragraph13
abbrev doubledGreeting (greetsFirst repliesShalom : Bool) : Bool := !greetsFirst && repliesShalom
abbrev mayGreet (theirFestival inTheirHouse : Bool) : Bool := !(theirFestival && inTheirHouse)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 5).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 5).take 6 = ["רב", "חסדא", "מקדים", "ויהיב", "להו", "שלמא"]) ∧
    (doubledGreeting true r = false ∧ doubledGreeting false true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 27).take 5 = ["לא", "נצרכא", "אלא", "ליום", "חגם"]) ∧
    (mayGreet true true = false ∧ mayGreet true false = true ∧ mayGreet false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.GreetingGentilesOnTheirFestival
